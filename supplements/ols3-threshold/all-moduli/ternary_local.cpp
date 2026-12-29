// Exact ternary tier: high precisions via 3-local unimodular operations;
// v3(Q)=1 via mod-9 Smith ranks. Every number here is an integer.
#include "matrix.hpp"
struct PairCell{int a,b;};
using Bmat=std::array<std::array<PairCell,81>,54>;
int ord3(int x){if(!x)return 100;int v=0;while(x%3==0)x/=3,v++;return v;}
long long maxmag=0;
void sub(PairCell&a,const PairCell&b,int f,int g){long long x=(long long)a.a*f-(long long)b.a*g,y=(long long)a.b*f-(long long)b.b*g;
 if(llabs(x)>1000000||llabs(y)>1000000)throw std::logic_error("entry limit");
 maxmag=std::max(maxmag,std::max(llabs(x),llabs(y)));a={int(x),int(y)};}
int r3(int n){int t=n%3;return t<0?t+3:t;}
std::pair<int,int> high(const Kmat&A,const Kmat&L){
 Bmat x;for(int i=0;i<54;i++)for(int j=0;j<81;j++)x[i][j]={A[i][j],L[i][j]};
 int vmax=0,r=0;
 for(;r<41;r++){
  int ii=-1,jj=-1,bval=100,bmag=1000001;
  for(int i=r;i<54&&bmag!=1;i++)for(int j=r;j<81;j++)if(x[i][j].a){
    int p=std::abs(x[i][j].a),v=ord3(p);
    if(v<bval||(v==bval&&p<bmag)){ii=i;jj=j;bval=v;bmag=p;if(p==1)break;}}
  if(ii<0)break;
  if(ii!=r)std::swap(x[ii],x[r]);
  if(jj!=r)for(int i=r;i<54;i++)std::swap(x[i][r],x[i][jj]);
  if(x[r][r].a<0)for(int j=r;j<81;j++)x[r][j]={-x[r][j].a,-x[r][j].b};
  int p=x[r][r].a;vmax=std::max(vmax,bval);
  for(int i=r+1;i<54;i++)if(int a=x[i][r].a){
    int g=std::gcd(p,std::abs(a)),f=p/g;
    if(f%3==0)throw std::logic_error("nonunit scaling");
    for(int j=r;j<81;j++)sub(x[i][j],x[r][j],f,a/g);}
  for(int j=r+1;j<81;j++)if(int a=x[r][j].a){
    int g=std::gcd(p,std::abs(a)),f=p/g;
    if(f%3==0)throw std::logic_error("nonunit scaling");
    for(int i=r+1;i<54;i++){sub(x[i][j],x[i][r],f,a/g);} x[r][j].a=0;}
 }
 int z=r;
 for(int i=r;i<54;i++)for(int j=r;j<81;j++)x[i][j].a=r3(x[i][j].b);
 for(int j=r;j<81&&z<41;j++){
    int i=z;while(i<54&&!x[i][j].a)i++;if(i==54)continue;
    std::swap(x[i],x[z]);int p=x[z][j].a;
    for(i=z+1;i<54;i++)if(int a=x[i][j].a){
      int f=r3(3-a*p);for(int h=j;h<81;h++)x[i][h].a=r3(x[i][h].a+f*x[z][h].a);}
    z++;
 }
 return {z,vmax};
}
template <class M>
int piv3(M a,int mod,int cap){
 const int n=a.size(),m=a[0].size();
 for(auto &row:a)for(int &v:row){v%=mod;if(v<0)v+=mod;}
 int r=0,h=1;
 for(;h<mod;h*=3){
  while(r<n && r<m){
   int ii=-1,jj=-1;
   for(int i=r;i<n&&ii<0;i++)for(int j=r;j<m;j++)if(a[i][j]/h%3){ii=i;jj=j;break;}
   if(ii<0)break;
   if(r==cap)return cap+1;
   std::swap(a[r],a[ii]);if(jj!=r)for(int i=r;i<n;i++)std::swap(a[i][r],a[i][jj]);
   int u=a[r][r]/h,inv=1;
   while(u*inv%(mod/h)!=1)++inv;
   for(int j=r;j<m;j++)a[r][j]=a[r][j]*inv%mod;
   if(a[r][r]!=h)throw std::logic_error("pivot3");
   for(int i=r+1;i<n;i++)if(a[i][r]){int f=mod-a[i][r]/h;
     for(int j=r;j<m;j++)a[i][j]=(a[i][j]+f*a[r][j])%mod;}
   ++r;
  }
 }
 return r;
}
int main(){
 init();std::array<Kmat,4>L;for(int k=0;k<4;k++)L[k]=pencil({},1,k);
 int n=0,low[2][6]{},miss=0,need[20]={};std::string line;
 std::ofstream badhi("ternary_high_unresolved.txt"),badlo("ternary_one_unresolved.txt");
 while(std::getline(std::cin,line)){
  int tag;auto x=decode(line,tag);++n;int best=100;
  for(int sgn:{1,-1}){
   auto y=x;for(auto &a:y)a*=sgn;int ix=sgn<0;bool ok=true;
   for(int k=0;k<3&&ok;k++)ok=piv3(cut(y,k,3),9,5)<=5;
   if(!ok){low[ix][0]++;continue;}
   for(int k=0;k<4&&ok;k++)if(piv3(pencil(y,3,k),9,40)>40){low[ix][k+1]++;ok=false;}
   if(ok){low[ix][5]++;emit(badlo,y,tag);}
  }
  for(int k=0;k<4;k++){
      auto [len,v]=high(pencil(x,0,k),L[k]);if(len==41)best=std::min(best,v);
      if(best==0)break;
  }
  if(best==100){miss++;badhi<<line<<"\n";}else ++need[best];
  if(n%10000==0)std::cerr<<"progress "<<n<<" high misses "<<miss<<"\n";
 }
 std::cerr<<"rows "<<n<<" signed representatives; high misses "<<miss<<" max-entry "<<maxmag<<"\n";
 for(int i=0;i<20;i++)if(need[i])std::cerr<<"sufficient v3(Q) > "<<i<<" records "<<need[i]<<"\n";
 for(int i=0;i<2;i++){std::cerr<<"v3=1 sign "<<i<<" eliminated at cuts, pencils, then survivors";
  for(auto n:low[i]){std::cerr<<" "<<n;}std::cerr<<"\n";}
}
