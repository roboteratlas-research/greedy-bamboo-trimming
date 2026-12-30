// Generates integer dual certificates. Only the independent verifier is trusted.
// Build with clang++ -std=c++17 -O3 zertifikat.cpp -o zertifikat
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <numeric>
#include <cstring>
#include <cmath>
#include <string>
using namespace std;
constexpr int N=14,K=130, T=2*N+4, M=(N+2)*(K+1);
using ll=long long;
int n,lim,w[K],show=8,halt=0,printdepth=0; double thr=2,cap=999;
ll tot=0,stat[K]={},attempt[K]={},found=0,checks=0,iterat=0,steps=0,start=0;
double fmaxs[K]={};
struct LP {
 double D[M][T];
 int B[M],R[T],m,d;
 void init(int dim){d=dim;m=0;fill(D[0],D[0]+d+1,0);iota(R,R+d,0);}
 inline double *row(){
  m++;B[m]=d+m-1;fill(D[m],D[m]+d+1,0);return D[m];
 }
 inline double solve(){
  const double eps=1.e-9;
  for(int count=0;;count++){
   int j=-1;iterat++;
   for(int i=0;i<d;i++) if(D[0][i]<-eps&&(j==-1||(count>28?R[i]<R[j]:D[0][i]<D[0][j]))) j=i;
   if(j==-1)return D[0][d];
   int p=-1; double rat=1e250;
   for(int a=1;a<=m;a++)if(D[a][j]>eps){
    double b=D[a][d]/D[a][j];
    if(p==-1||b<rat-eps || (b<=rat+eps&&B[a]<B[p]))p=a,rat=b;
   }
   if(p<0||count>500)return 1000;
   double *v=D[p],inv=1/v[j];v[j]=1.;
   for(int c=0;c<=d;c++)v[c]*=inv;
   for(int a=0;a<=m;a++)if(a!=p&&fabs(D[a][j])>1e-12){
    double *y=D[a];double q=y[j];y[j]=0;
    for(int c=0;c<=d;c++)y[c]-=q*v[c];
   }
   swap(B[p],R[j]);
  }
 }
};
LP lp;
int top=2,bottom=1;
int code[M];
double score(int len,int u,bool zero=false){
 int pp[N][N]={},last[N],ratio[N][N]={},den[N][N]={};
 fill(last,last+u,len);
 lp.init(zero?u:2*u);
 auto v=lp.row();fill(v,v+u,1.);v[lp.d]=1.;
 for(int p=len-1;p>=0;--p){
  int i=w[p];int a=last[i]-p;
  bool ii=!zero&&last[i]==len;
  if(!p){lp.D[0][i]=-a;if(ii)lp.D[0][i+u]=-1;}
  for(int j=0;j<u;j++)if(j!=i){
   int b=last[j]-p;bool jj=!zero&&last[j]==len;
   if(!ii&&!jj){
    if(b*den[i][j]>a*ratio[i][j]||!den[i][j])den[i][j]=a,ratio[i][j]=b,pp[i][j]=p;
   }else{
    v=lp.row();code[lp.m]=p*n+j;v[i]=-a;v[j]=b;if(ii)v[u+i]=-1;if(jj)v[u+j]=1;
   }
  }
  last[i]=p;
 }
 for(int i=0;i<u;i++)for(int j=0;j<u;j++)if(den[i][j]){
  v=lp.row();code[lp.m]=pp[i][j]*n+j;v[i]=-den[i][j];v[j]=ratio[i][j];
 }
 checks++;
 return lp.solve();
}
// Fraction-free Gauss-Jordan for the dual equations of the chosen basis.
// The checker reconstructs and verifies the inequalities independently.
using big = __int128_t;
struct BadBasis {};
void ensure(bool ok){if(!ok)throw BadBasis{};}
ll retry=0;
bool emit(int len,int u,bool initial){
 int m=0,p=0,vars[T],rows[T];
 for(int j=1;j<=lp.m;j++)if(lp.B[j]<lp.d)vars[m++]=lp.B[j];
 for(int j=0;j<lp.d;j++)if(lp.R[j]>=lp.d)rows[p++]=lp.R[j]-lp.d+1;
 ensure(m==p);
 big a[T][T+1]={},den=1;
 auto h=[&](int k,int i,int var)->int{
  int l=k+1;while(l<len&&w[l]!=i)l++;
  if(i==var)return l-k;
  return int(i+u==var&&l==len);
 };
 for(int i=0;i<m;i++){
  for(int j=0;j<m;j++){
   int c=code[rows[j]],k=c/n;
   a[i][j]=rows[j]==1 ? int(vars[i]<u) : h(k,c%n,vars[i])-h(k,w[k],vars[i]);
  }
  a[i][m]=h(0,w[0],vars[i]);
 }
 for(int j=0;j<m;j++){
  int t=j;while(t<m&&!a[t][j])t++;ensure(t<m);
  if(t!=j)swap(a[j],a[t]);
  big pivot=a[j][j];
  for(int i=0;i<m;i++)if(i!=j){
   for(int b=0;b<=m;b++)if(b!=j){
    big x,y,z;
    ensure(!__builtin_mul_overflow(pivot,a[i][b],&x));
    ensure(!__builtin_mul_overflow(a[i][j],a[j][b],&y));
    ensure(!__builtin_sub_overflow(x,y,&z));
    ensure(z%den==0);a[i][b]=z/den;
   }
   a[i][j]=0;
  }
  den=pivot;
 }
 if(den<0){den=-den;for(int i=0;i<m;i++)a[i][m]=-a[i][m];}
 ensure(den>0&&den<(big(1)<<60));
 vector<pair<int,ll>> q;ll g=den;
 for(int j=0;j<m;j++){
  ensure(a[j][m]>=0&&a[j][m]<(big(1)<<62));
  if(rows[j]==1)ensure(bottom*a[j][m]<=top*den);
  else if(a[j][m]){
   q.push_back({code[rows[j]],(ll)a[j][m]});g=gcd(g,(ll)a[j][m]);
  }
 }
 sort(q.begin(),q.end());
 big slack=0;
 for(int i=0;i<lp.d;i++){
  big delta=(i<u?top*den:0)-bottom*h(0,w[0],i)*den;
  for(auto [c,t]:q)delta+=big(bottom)*t*(h(c/n,c%n,i)-h(c/n,w[c/n],i));
  ensure(delta>=0);
  if(i<u)slack+=delta;
 }
 if(!slack&&n<=7)return false;
 printf("%c %lld",initial?'+':'-',(ll)den/g);
 for(const auto& v:q)printf(" %d %lld",v.first,v.second/g);
 puts("");return true;
}
void visit(int len,int u){
 if(len>=K){fprintf(stderr,"Too deep\n");exit(1);}
 tot++;attempt[len]++;
 // A degenerate or numerically unreliable basis is never trusted.
 // In that case keep the whole search branch open.
 try{if(score(len,u)<=thr+1.e-8&&emit(len,u,false))return;}
 catch(BadBasis&){retry++;}
 stat[len]++;
 if(score(len,u,true)>thr+1.e-8){fprintf(stderr,"Open initial candidate\n");exit(1);}
 if(!emit(len,u,true)){fprintf(stderr,"Equality at zero start, len=%d\n",len);exit(2);}
 for(int i=0;i<min(n,u+1);i++){
  w[len]=i;visit(len+1,max(u,i+1));
 }
}
int main(int argc,char** argv){
 n=argc>1?atoi(argv[1]):7;if(n<1||n>8)return 1;
 if(n==8){top=1710;bottom=839;thr=double(top)/bottom;}
 if(n!=8)printf("BGT %d 2\n",n);else printf("BGT 8 1710/839\n");
 w[0]=0;try{visit(1,1);}catch(BadBasis&){fprintf(stderr,"Cannot certify initial data at node %lld\n",tot);return 2;}
 fprintf(stderr,"Exact basis rejected, node expanded: %lld\n",retry);
 fprintf(stderr,"nodes %lld\n",tot);
 for(int j=1;attempt[j];j++)fprintf(stderr,"%3d %9lld %9lld\n",j,attempt[j],stat[j]);
 return 0;
}

