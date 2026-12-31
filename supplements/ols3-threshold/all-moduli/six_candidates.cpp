#include "matrix.hpp"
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
 init();int n=0,st[5]={};std::string line;
 while(getline(cin,line)){std::istringstream ss(line);int G,tag;ss>>G;if(G%6)continue;std::string rest;std::getline(ss,rest);auto x=decode(rest,tag);++n;
 for(int f:{-1,1}){auto y=x;for(int &v:y)v*=f;bool good=true;
 for(int k=0;k<3&&good;k++){Smith<Mat9> s{cut(y,k,6)};good=s.reduce(2,2,5)<=5;}
 if(!good){st[0]++;continue;}
 for(int k=0;k<3&&good;k++)good=piv3(cut(y,k,6),9,5)<=5;
 if(!good){st[1]++;continue;}
 for(int k=0;k<4&&good;k++){Smith<Kmat> s{pencil(y,6,k)};good=s.reduce(2,2,40)<=40;}
 if(!good){st[2]++;continue;}
 for(int k=0;k<4&&good;k++)good=piv3(pencil(y,6,k),9,40)<=40;
 if(!good){st[3]++;continue;}
 st[4]++;emit(std::cout,y,tag);
 }}
 std::cerr<<"Q=6 signed candidates "<<2*n<<" eliminated mod4 cuts, mod9 cuts, mod4 pencil, mod9 pencil, remaining ";for(int q:st)std::cerr<<q<<" ";std::cerr<<"\n";
}
