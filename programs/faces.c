// Largest number of faces over all pairings of the legs of v complete bubbles (exhaustive), or over a random search (annealed).
// Faces are counted incrementally while the pairing is built.  ./faces facts.txt NAME x v     ./faces facts.txt NAME a v STEPS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MX 64
static int n,R,v,N,P[16][16],e[16][MX],M[MX],adj[8][8]; static long long hist[400],leaves; static int F;
static int conn(void){int s=1,ch=1;while(ch){ch=0;for(int a=0;a<v;a++)if(s>>a&1)for(int b=0;b<v;b++)if(!(s>>b&1)&&adj[a][b]){s|=1<<b;ch=1;}}return s==(1<<v)-1;}
static void rec(int left){
  if(!left){leaves++;if(conn())hist[F]++;return;}
  int x=0;while(M[x]>=0)x++;
  for(int y=x+1;y<N;y++)if(M[y]<0){
    int sx[16],sy[16],F0=F;
    for(int i=0;i<R;i++){int a=e[i][x],b=e[i][y];sx[i]=a;sy[i]=b;if(a==y)F++;else{e[i][a]=b;e[i][b]=a;}}
    M[x]=y;M[y]=x;adj[x/n][y/n]++;if(x/n!=y/n)adj[y/n][x/n]++;
    rec(left-1);
    adj[x/n][y/n]--;if(x/n!=y/n)adj[y/n][x/n]--;M[x]=M[y]=-1;F=F0;
    for(int i=0;i<R;i++){int a=sx[i],b=sy[i];if(a!=y){e[i][a]=x;e[i][b]=y;}}
  }}
static int full(void){int f=0;static int st[MX];static int t=0;for(int i=0;i<R;i++){t++;for(int s=0;s<N;s++)if(st[s]!=t){f++;int x=s;do{int y=x/n*n+P[i][x%n];st[x]=t;st[y]=t;x=M[y];}while(x!=s);}}return f;}
static unsigned long long S=88172645463325252ULL;static double rn(void){S^=S<<13;S^=S>>7;S^=S<<17;return (S>>11)*(1.0/9007199254740992.0);}
static void mkadj(void){memset(adj,0,sizeof adj);for(int x=0;x<N;x++){adj[x/n][M[x]/n]++;}}
int main(int c,char**a){ // file name mode v [steps]
  FILE*f=fopen(a[1],"r");char nm[64];int A,ok=0;
  while(!ok&&fscanf(f,"%63s %d %d",nm,&n,&A)==3){R=n-1;for(int i=0;i<R;i++)for(int x=0;x<n;x++)if(fscanf(f,"%d",&P[i][x])!=1)return 2;ok=!strcmp(nm,a[2]);}
  if(!ok)return 3; v=atoi(a[4]);N=n*v; double bound=R+v*R*(R-1)/4.0;
  if(a[3][0]=='x'){for(int x=0;x<N;x++){M[x]=-1;for(int i=0;i<R;i++)e[i][x]=x/n*n+P[i][x%n];}
    rec(N/2);int m=399;while(m&&!hist[m])m--;int m2=m-1;while(m2>0&&!hist[m2])m2--;
    long long pred=v==2?A:v==4?6LL*n*n*A*A:0;
    printf("exhaustive %-12s v=%d matchings=%lld bound=%.1f maxF=%d (count %lld, mirror melons predicted by the two-point equation %lld) next F=%d %s\n",nm,v,leaves,bound,m,hist[m],pred,m2,m<=bound&&((v%2==0&&v<=4)?(m==bound&&hist[m]==pred):m<bound)?"OK":"CHECK");
  } else {long st=atol(a[5]);int best=0,B[MX];
    for(int r=0;r<4;r++){for(int x=0;x<N;x++)M[x]=-1;for(int x=0;x<N;x++)if(M[x]<0){int y;do y=rn()*N;while(y==x||M[y]>=0);M[x]=y;M[y]=x;}
      int cur=full();for(long k=0;k<st;k++){double T=2.5*(1-(double)k/st)+0.25;int x=rn()*N,y=rn()*N;if(y==x||y==M[x])continue;int p=M[x],q=M[y];
        M[x]=y;M[y]=x;M[p]=q;M[q]=p;int g=full();mkadj();
        if(conn()&&(g>=cur||rn()<exp((g-cur)/T))){cur=g;if(g>best){best=g;memcpy(B,M,sizeof B);}}else{M[x]=p;M[p]=x;M[y]=q;M[q]=y;}}}
    printf("annealed   %-12s v=%d bound=%.1f best F found=%d %s\n",nm,v,bound,best,best<=bound?"OK":"VIOLATION");
    FILE*o=fopen("best.txt","a");fprintf(o,"%s %d %d",nm,v,best);for(int x=0;x<N;x++)fprintf(o," %d",B[x]);fprintf(o,"\n");fclose(o);}
  return 0;}
