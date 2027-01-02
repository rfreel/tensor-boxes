/* right_diagram_kernel.c -- restricted kernel, C11 + GNU 128-bit integers.
 * No heap calls. Fixed dimensions, bounded search, no timing guarantee.
 * Include in one translation unit. Trusted caller supplies initialized objects
 * and arrays of the stated lengths. FNV is diagnostic only.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <float.h>
__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;
typedef enum {K3_FALSIFIED,K3_UNRESOLVED,K3_VERIFIED} K3Status;
#define F K3_FALSIFIED
#define U K3_UNRESOLVED
#define T K3_VERIFIED
static inline K3Status k3_and(K3Status a,K3Status b){
 if(a==F||b==F)return F;
 return a==T&&b==T?T:U;
}
enum {INV_EXACT_Q=1,INV_RIGHT_DIAGRAM_IC7=2,INV_NO_UNRESOLVED_COERCE=4,
 INV_PRIME_FIELD_GATE=8,INV_EXACT_MC_CURVATURE=16,INV_HARD_FUEL_CAP=32,
 INV_NEGATIVE_CONTROLS=64,INV_EXEMPLAR_ALL=127};
typedef struct{
 char objective_id[64]; uint32_t invariant_mask;
 bool forbid_unresolved_coercion,require_negative_controls,authorized_objective_change;
 uint64_t seal_fnv1a;
} IntentRoot;
static inline uint64_t intent_compute_seal(const IntentRoot *a){
 uint64_t h=UINT64_C(14695981039346656037);
 const uint64_t mult=UINT64_C(1099511628211);
 for(size_t i=0;i<64;i++)h=(h^(unsigned char)a->objective_id[i])*mult;
 for(unsigned i=0;i<32;i+=8)h=(h^((a->invariant_mask>>i)&255u))*mult;
 h=(h^(uint64_t)a->forbid_unresolved_coercion)*mult;
 h=(h^(uint64_t)a->require_negative_controls)*mult;
 return (h^(uint64_t)a->authorized_objective_change)*mult;
}
static inline IntentRoot intent_create_exemplar(void){
 IntentRoot a={"EXEMPLAR_CODE_AND_MATH_QUALITY",127,true,true,false,0};
 a.seal_fnv1a=intent_compute_seal(&a);return a;
}
static inline bool intent_validate(const IntentRoot *a,uint32_t required){
 const IntentRoot p=intent_create_exemplar();
 return a&&memcmp(a->objective_id,p.objective_id,64)==0&&
 a->invariant_mask==p.invariant_mask&&(required&127u)==required&&
 a->forbid_unresolved_coercion&&a->require_negative_controls&&
 !a->authorized_objective_change&&a->seal_fnv1a==p.seal_fnv1a;
}
typedef struct{int64_t num,den;} Rat;
static inline u128 mag(i128 a){return a<0?(u128)(-(a+1))+1u:(u128)a;}
static inline u128 gcd128(u128 a,u128 b){
 while(b){u128 t=a%b;a=b;b=t;}return a;
}
static inline bool rat_valid(Rat a){
 return a.den>0&&gcd128(mag(a.num),(u128)a.den)==1;
}
static inline bool rat_make(i128 n,i128 d,Rat *out){
 if(!d||!out)return false;
 u128 a=mag(n),b=mag(d),g=gcd128(a,b);
 a/=g;b/=g;
 bool neg=(n<0)!=(d<0);
 if(b>(u128)INT64_MAX||a>(u128)INT64_MAX+(u128)neg)return false;
 *out=(Rat){(int64_t)(neg?-(i128)a:(i128)a),(int64_t)b};return true;
}
/* Products <= 2^126. Sum of two numerator products <= 2^127-2^64. */
static inline bool rat_add(Rat a,Rat b,Rat *out){
 return rat_valid(a)&&rat_valid(b)&&rat_make((i128)a.num*b.den+(i128)b.num*a.den,(i128)a.den*b.den,out);
}
static inline bool rat_sub(Rat a,Rat b,Rat *out){
 return rat_valid(a)&&rat_valid(b)&&rat_make((i128)a.num*b.den-(i128)b.num*a.den,(i128)a.den*b.den,out);
}
static inline bool rat_mul(Rat a,Rat b,Rat *out){
 return rat_valid(a)&&rat_valid(b)&&rat_make((i128)a.num*b.num,(i128)a.den*b.den,out);
}
static inline bool rat_lt(Rat a,Rat b){return (i128)a.num*b.den<(i128)b.num*a.den;}
static inline bool rat_eq(Rat a,Rat b){return rat_valid(a)&&a.num==b.num&&a.den==b.den;}
#define MAX_LEAVES 16
#define MAX_MODULES 16
#define MAX_PROPS 16
#define RDK_CAP 1000000u
typedef struct{uint16_t leaf_mask;int64_t phi[16];Rat local_cost;} LocalProp;
typedef struct{size_t n_props;LocalProp props[16];} ModuleSlot;
typedef struct{
 K3Status status;const char *reason;
 size_t valid_count,pruned_misaligned,steps_used,best_choice[16];
 int64_t best_phi[16];uint16_t best_mask;Rat best_cost;bool has_best,witness_verified;
} GluingResult;
static inline int64_t mod_pos(int64_t x,int64_t q){
 int64_t r=x%q;return r<0?r+q:r;
}
static inline bool verify_gluing_witness(const ModuleSlot *v,size_t n,int64_t q,const GluingResult *r){
 if(!v||!r||!n||n>16||q<2||!r->has_best)return false;
 Rat sum={0,1};uint16_t mask=0;
 for(size_t i=0;i<n;i++){
  if(v[i].n_props>16||r->best_choice[i]>=v[i].n_props)return false;
  const LocalProp *p=&v[i].props[r->best_choice[i]];
  for(unsigned j=0;j<16;j++)if((p->leaf_mask&(1u<<j))&&
     mod_pos(p->phi[j],q)!=r->best_phi[j])return false;
  mask|=p->leaf_mask;
  if(!rat_add(sum,p->local_cost,&sum))return false;
 }
 return mask==r->best_mask&&rat_eq(sum,r->best_cost);
}
typedef struct{uint16_t mask;int64_t phi[16];size_t pick[16];Rat cost;} Path;
static bool search(const ModuleSlot *v,size_t n,int64_t q,size_t fuel,
                   size_t i,const Path *a,GluingResult *r){
 if(i==n){
  r->valid_count++;
  if(!r->has_best||rat_lt(a->cost,r->best_cost)){
   r->has_best=true;r->best_cost=a->cost;r->best_mask=a->mask;
   memcpy(r->best_phi,a->phi,sizeof a->phi);
   memcpy(r->best_choice,a->pick,sizeof a->pick);
  }
  return true;
 }
 for(size_t k=0;k<v[i].n_props;k++){
  if(r->steps_used>=fuel){r->reason="fuel";return false;}
  r->steps_used++;
  const LocalProp *p=&v[i].props[k];Path b=*a;bool ok=true;
  for(unsigned j=0;j<16;j++)if(p->leaf_mask&(1u<<j)){
   int64_t x=mod_pos(p->phi[j],q);
   if((a->mask&(1u<<j))&&x!=a->phi[j]){ok=false;break;}
   b.phi[j]=x;
  }
  if(!ok){r->pruned_misaligned++;continue;}
  b.pick[i]=k;b.mask|=p->leaf_mask;
  if(!rat_add(a->cost,p->local_cost,&b.cost)){r->reason="range";return false;}
  if(!search(v,n,q,fuel,i+1,&b,r))return false;
 }
 return true;
}
static inline GluingResult right_diagram_glue(const IntentRoot *ir,const ModuleSlot *v,size_t n,int64_t q,size_t fuel){
 GluingResult r={.status=F,.reason="input"};
 if(!intent_validate(ir,127)||!v||!n||n>16||q<2)return r;
 for(size_t i=0;i<n;i++){
  if(!v[i].n_props||v[i].n_props>16)return r;
  for(size_t j=0;j<v[i].n_props;j++)if(!rat_valid(v[i].props[j].local_cost))return r;
 }
 Path start={.cost={0,1}};
 if(!search(v,n,q,fuel<RDK_CAP?fuel:RDK_CAP,0,&start,&r)){
  return (GluingResult){.status=U,.reason=r.reason,.steps_used=r.steps_used};
 }
 if(!r.has_best){r.reason="infeasible";return r;}
 if(!verify_gluing_witness(v,n,q,&r))return (GluingResult){.status=U,.reason="replay"};
 r.witness_verified=true;r.status=T;r.reason="ok";return r;
}
#define MAX_CODE_M 32
#define MAX_CODE_N 32
typedef struct{int64_t m[32][32];} IntMat;
typedef struct{
 K3Status status;const char *reason;size_t rank_H;int64_t genus_g;
 size_t dim_H0,dim_H1;int64_t sol[32],cokernel_witness[32];
 bool primal_verified,dual_verified;
} CodeCurveResult;
static inline uint64_t mulmod(uint64_t a,uint64_t b,uint64_t p){
 return (uint64_t)((u128)a*b%p);
}
static inline uint64_t power(uint64_t a,uint64_t e,uint64_t p){
 uint64_t x=1;
 for(;e;e>>=1){if(e&1u)x=mulmod(x,a,p);a=mulmod(a,a,p);}
 return x;
}
static inline bool is_prime_i64(int64_t v){
 if(v<2)return false;
 if(v%2==0)return v==2;
 uint64_t p=(uint64_t)v,d=p-1;unsigned s=0;
 while(!(d&1u)){d>>=1;s++;}
 static const uint64_t bases[]={2,325,9375,28178,450775,9780504,1795265022};
 for(size_t i=0;i<7;i++){
  uint64_t a=bases[i]%p;
  if(!a)continue;
  uint64_t x=power(a,d,p);
  if(x==1)continue;
  for(unsigned j=1;j<s&&x!=p-1;j++)x=mulmod(x,x,p);
  if(x!=p-1)return false;
 }
 return true;
}
static inline size_t leader(const size_t *par,size_t k){
 while(par[k]!=k){k=par[k];}return k;
}
/* Separate replay uses signed i128 and reduces after every term. */
static inline bool field_replay(size_t m,size_t n,const IntMat *h,const int64_t *b,
 int64_t p,const int64_t *x,bool dual){
 if(!h||!b||!x||!m||!n||m>32||n>32||!is_prime_i64(p))return false;
 for(size_t i=0;i<(dual?n:m);i++){
  i128 sum=dual?0:-(i128)b[i];
  for(size_t j=0;j<(dual?m:n);j++){
   if(x[j]<0||x[j]>=p)return false;
   sum=(sum+(i128)x[j]*(dual?h->m[j][i]:h->m[i][j]))%p;
  }
  if(sum)return false;
 }
 if(!dual)return true;
 i128 dot=0;
 for(size_t j=0;j<m;j++)dot=(dot+(i128)b[j]*x[j])%p;
 return dot!=0;
}
static inline CodeCurveResult code_to_curve_solve(const IntentRoot *ir,size_t m,size_t n,
 const IntMat *h,const int64_t *b,int64_t prime){
 CodeCurveResult r={.status=F,.reason="input"};
 if(!intent_validate(ir,127)||!h||!b||!m||!n||m>32||n>32||!is_prime_i64(prime))return r;
 const uint64_t p=(uint64_t)prime;
 uint64_t a[32][65]={{0}};size_t par[64],pivot[32],rank=0;
 for(size_t i=0;i<m+n;i++)par[i]=i;
 for(size_t i=0;i<m;i++){
  for(size_t j=0;j<n;j++){
   a[i][j]=(uint64_t)mod_pos(h->m[i][j],prime);
   if(a[i][j]){
    size_t x=leader(par,i),y=leader(par,m+j);
    if(x==y)r.genus_g++;else par[x]=y;
   }
  }
  a[i][n]=(uint64_t)mod_pos(b[i],prime);a[i][n+1+i]=1;
 }
 for(size_t j=0;j<n&&rank<m;j++){
  size_t t=rank;
  while(t<m&&!a[t][j])t++;
  if(t==m)continue;
  const uint64_t inv=power(a[t][j],p-2,p);
  for(size_t k=0;k<=n+m;k++){
   uint64_t val=a[t][k];a[t][k]=a[rank][k];a[rank][k]=mulmod(val,inv,p);
  }
  for(size_t i=0;i<m;i++)if(i!=rank){
   uint64_t factor=a[i][j];
   for(size_t k=0;k<=n+m;k++)a[i][k]=(a[i][k]+p-mulmod(factor,a[rank][k],p))%p;
  }
  pivot[rank++]=j;
 }
 r.rank_H=rank;r.dim_H0=n-rank;r.dim_H1=m-rank;
 for(size_t i=rank;i<m;i++)if(a[i][n]){
  for(size_t k=0;k<m;k++)r.cokernel_witness[k]=(int64_t)a[i][n+1+k];
  if(!field_replay(m,n,h,b,prime,r.cokernel_witness,true))
   return (CodeCurveResult){.status=U,.reason="dual replay"};
  r.dual_verified=true;r.reason="inconsistent";return r;
 }
 for(size_t i=0;i<rank;i++)r.sol[pivot[i]]=(int64_t)a[i][n];
 if(!field_replay(m,n,h,b,prime,r.sol,false))
  return (CodeCurveResult){.status=U,.reason="primal replay"};
 r.status=T;r.primal_verified=true;r.reason="ok";return r;
}
#define MAX_PTS 64
typedef struct{int64_t x,y;} Pt2i;
typedef struct{
 K3Status status;const char *reason;size_t hull_vertices;
 u128 lo,hi,den;uint64_t alphabet; /* guaranteed price interval: [lo,hi]/den times log2(alphabet) */
 double half_perim_lo,half_perim_hi,tensor_price_bits; /* display only */
} PriceResult;
/* Compare two signed products without subtracting. Each magnitude fits u128. */
static inline bool left_turn(Pt2i o,Pt2i a,Pt2i b){
 i128 x=(i128)a.x-o.x,y=(i128)a.y-o.y,u=(i128)b.x-o.x,v=(i128)b.y-o.y;
 u128 l=mag(x)*mag(v),r=mag(y)*mag(u);
 bool ln=l!=0&&((x<0)!=(v<0)),rn=r!=0&&((y<0)!=(u<0));
 return ln!=rn?rn:(ln?l<r:l>r);
}
static inline u128 root128(u128 n){
 u128 x=0;
 for(u128 bit=(u128)1<<63;bit;bit>>=1){
  u128 y=x|bit;if(y*y<=n)x=y;
 }
 return x;
}
static inline PriceResult exact_hull_tensor_price(const IntentRoot *ir,const Pt2i *in,
 size_t n,int64_t grid,uint64_t alphabet){
 PriceResult r={.status=F,.reason="input"};
 if(!intent_validate(ir,127)||!in||!n||n>64||grid<=0||alphabet<2)return r;
 Pt2i a[64],h[128];size_t u=0,k=0;
 for(size_t i=0;i<n;i++){
  Pt2i p=in[i];size_t j=u;
  while(j&&(a[j-1].x>p.x||(a[j-1].x==p.x&&a[j-1].y>p.y))){
   a[j]=a[j-1];j--;
  }
  a[j]=p;u++;
 }
 u=1;
 for(size_t i=1;i<n;i++)if(a[i].x!=a[u-1].x||a[i].y!=a[u-1].y)a[u++]=a[i];
 for(size_t i=0;i<u;i++){
  while(k>=2&&!left_turn(h[k-2],h[k-1],a[i]))k--;
  h[k++]=a[i];
 }
 size_t lower=k;
 for(size_t i=u-1;i>0;i--){
  while(k>lower&&!left_turn(h[k-2],h[k-1],a[i-1]))k--;
  h[k++]=a[i-1];
 }
 if(u>1)k--;
 r.hull_vertices=k;r.alphabet=alphabet;
 /* Uniform scale. Fall back to exact coarse 129-bit distance enclosure
    via halving each coordinate with floor/ceil bounds. */
 const u128 scale=1000000;
 r.den=2u*(u128)grid*scale;
 for(size_t i=0;i<k;i++){
  Pt2i p=h[i],q=h[(i+1)%k];
  u128 x=mag((i128)p.x-q.x),y=mag((i128)p.y-q.y);
  if(x<=UINT64_MAX/(2u*scale)&&y<=UINT64_MAX/(2u*scale)){
   u128 d=(x*x+y*y)*scale*scale,t=root128(d);
   r.lo+=t;r.hi+=t+(u128)(t*t!=d);
  }else{
   u128 l=x/2,b=y/2,c=(x+1)/2,d=(y+1)/2;
   u128 z=c*c+d*d,t=root128(z);
   r.lo+=2u*scale*root128(l*l+b*b);
   r.hi+=2u*scale*(t+(u128)(t*t!=z));
  }
 }
 r.half_perim_lo=(double)r.lo/(double)r.den;
 r.half_perim_hi=(double)r.hi/(double)r.den;
 r.tensor_price_bits=0.5*(r.half_perim_lo+r.half_perim_hi)*log2((double)alphabet);
 r.status=T;r.reason="symbolic interval";return r;
}
#define MAX_DIM 8
typedef struct{Rat m[8][8];} RatMat;
static inline void mat_zero(RatMat *a){
 for(size_t i=0;i<8;i++)for(size_t j=0;j<8;j++)a->m[i][j]=(Rat){0,1};
}
static inline bool lower_mat(size_t n,const RatMat *a,const int64_t *w){
 if(!a||!w||n<1||n>8)return false;
 for(size_t i=0;i<n;i++)for(size_t j=0;j<n;j++){
  Rat x=a->m[i][j];
  if(!rat_valid(x)||(x.num&&w[i]>=w[j]))return false;
 }
 return true;
}
static inline bool mat_mul_rat(size_t n,const RatMat *a,const RatMat *b,RatMat *c){
 if(!n||n>8||!a||!b||!c)return false;
 RatMat t;mat_zero(&t);
 for(size_t i=0;i<n;i++)for(size_t j=0;j<n;j++)for(size_t k=0;k<n;k++){
  Rat x;
  if(!rat_mul(a->m[i][k],b->m[k][j],&x)||!rat_add(t.m[i][j],x,&t.m[i][j]))return false;
 }
 *c=t;return true;
}
static inline bool diff_mat(size_t n,const RatMat *a,const RatMat *b,RatMat *c){
 RatMat t;mat_zero(&t);
 for(size_t i=0;i<n;i++)for(size_t j=0;j<n;j++)
  if(!rat_sub(a->m[i][j],b->m[i][j],&t.m[i][j]))return false;
 *c=t;return true;
}
static inline bool same_mat(size_t n,const RatMat *a,const RatMat *b){
 for(size_t i=0;i<n;i++)for(size_t j=0;j<n;j++)
  if(!rat_eq(a->m[i][j],b->m[i][j]))return false;
 return true;
}
typedef enum{MC_MODE_LINEAR_ORDER2,MC_MODE_EXACT_HPL} MCMode;
/* Legacy mode names. This result certifies eta=(a-eta)^2 ONLY. */
typedef struct{
 K3Status status;bool fixed_point,catalan_series_match;size_t iterations;RatMat eta;
} FixedPointResult;
static inline FixedPointResult matrix_fixed_point(const IntentRoot *ir,size_t n,
 const RatMat *a,const int64_t *w,MCMode mode){
 if(!intent_validate(ir,127)||!lower_mat(n,a,w)||
    (mode!=MC_MODE_LINEAR_ORDER2&&mode!=MC_MODE_EXACT_HPL))
  return (FixedPointResult){.status=F};
 FixedPointResult r={.status=U};mat_zero(&r.eta);
 RatMat b,next,series,pow_a;
 const size_t limit=mode==MC_MODE_LINEAR_ORDER2?1:n;
 for(size_t i=0;i<limit;i++){
  if(!diff_mat(n,a,&r.eta,&b)||!mat_mul_rat(n,&b,&b,&next))goto unknown;
  r.iterations++;
  if(same_mat(n,&next,&r.eta))break;
  r.eta=next;
 }
 if(!diff_mat(n,a,&r.eta,&b)||!mat_mul_rat(n,&b,&b,&next)||
    !same_mat(n,&next,&r.eta))goto unknown;
 static const int64_t coeff[]={0,0,1,-2,5,-14,42,-132};
 mat_zero(&series);
 if(!mat_mul_rat(n,a,a,&pow_a))goto unknown;
 for(size_t k=2;k<n;k++){
  for(size_t i=0;i<n;i++)for(size_t j=0;j<n;j++){
   Rat term;
   if(!rat_mul(pow_a.m[i][j],(Rat){coeff[k],1},&term)||
      !rat_add(series.m[i][j],term,&series.m[i][j]))goto unknown;
  }
  if(k+1<n&&!mat_mul_rat(n,&pow_a,a,&pow_a))goto unknown;
 }
 if(!same_mat(n,&r.eta,&series))goto unknown;
 r.fixed_point=true;r.catalan_series_match=true;r.status=T;return r;
unknown:
 return (FixedPointResult){.status=U};
}
/* Concrete exterior DGA over Q: dx=dy=0, dz=x wedge y.
 * Input Xx+Yy, permitted correction Zz. Fixed finite observables X,Y.
 * Curvature coefficients of Xx+Yy-Zz are [X,Y]-Z, [Z,X], [Z,Y].
 * This is not a model of arbitrary residues or arbitrary DGAs. */
typedef struct{K3Status status;const char *reason;RatMat eta;} CurvatureResult;
static inline bool comm(size_t n,const RatMat *a,const RatMat *b,RatMat *out){
 RatMat x,y;
 return mat_mul_rat(n,a,b,&x)&&mat_mul_rat(n,b,a,&y)&&diff_mat(n,&x,&y,out);
}
static inline K3Status verify_flat(const IntentRoot *ir,size_t n,const RatMat *x,
 const RatMat *y,const RatMat *z,const int64_t *w){
 if(!intent_validate(ir,127)||!lower_mat(n,x,w)||!lower_mat(n,y,w)||!lower_mat(n,z,w))return F;
 RatMat zero,c;mat_zero(&zero);
 if(!comm(n,x,y,&c))return U;
 if(!same_mat(n,&c,z))return F;
 if(!comm(n,z,x,&c))return U;
 if(!same_mat(n,&c,&zero))return F;
 if(!comm(n,z,y,&c))return U;
 return same_mat(n,&c,&zero)?T:F;
}
static inline CurvatureResult exact_boundary_curvature_solve(const IntentRoot *ir,
 size_t n,const RatMat *x,const RatMat *y,const int64_t *w){
 if(!intent_validate(ir,127)||!lower_mat(n,x,w)||!lower_mat(n,y,w))
  return (CurvatureResult){.status=F,.reason="input"};
 RatMat z;
 if(!comm(n,x,y,&z))return (CurvatureResult){.status=U,.reason="range"};
 K3Status s=verify_flat(ir,n,x,y,&z,w);
 if(s!=T)return (CurvatureResult){.status=s,.reason=s==F?"nonzero residual":"range"};
 return (CurvatureResult){.status=T,.reason="flat in declared DGA",.eta=z};
}
/* Aggregate for this restricted profile. Controls run inside the gate.
   Local receipts alone do not authorize release. */
typedef struct{
 const ModuleSlot *slots;size_t count;int64_t modulus;size_t fuel;
 const IntMat *matrix;size_t rows,cols;const int64_t *rhs;int64_t prime;
 const Pt2i *points;size_t point_count;int64_t grid;uint64_t alphabet;
 const RatMat *x,*y;const int64_t *weights;size_t dimension;
} KernelInput;
typedef struct{GluingResult glue;CodeCurveResult code;PriceResult price;CurvatureResult curvature;} Bundle;
static bool controls(void){
 const IntentRoot ir=intent_create_exemplar();
 IntentRoot bad=ir;bad.authorized_objective_change=true;bad.seal_fnv1a=intent_compute_seal(&bad);
 if(intent_validate(&bad,127)||k3_and(U,T)!=U||k3_and((K3Status)99,T)==T)return false;
 bad=ir;bad.objective_id[0]='B';bad.seal_fnv1a=intent_compute_seal(&bad);
 if(intent_validate(&bad,127)||rat_valid((Rat){2,2}))return false;
 Rat t;
 if(rat_mul((Rat){INT64_MAX,1},(Rat){INT64_MAX,1},&t)||
    rat_add((Rat){INT64_MAX,INT64_MAX-1},(Rat){INT64_MAX,INT64_MAX-2},&t))return false;
 ModuleSlot v[2]={0};v[0].n_props=2;v[1].n_props=1;
 LocalProp item={.leaf_mask=1,.local_cost={1,1}};
 v[0].props[0]=item;v[0].props[1]=item;v[1].props[0]=item;
 GluingResult g=right_diagram_glue(&ir,v,2,5,2);
 if(g.status!=U||g.has_best||g.witness_verified)return false;
 v[1].props[0].phi[0]=1;
 if(right_diagram_glue(&ir,v,2,5,8).status!=F)return false;
 v[1].props[0].phi[0]=0;v[1].props[0].local_cost.num=INT64_MAX;
 if(right_diagram_glue(&ir,v,2,5,8).status!=U)return false;
 const IntMat h={.m={{1,1,0,1,0},{0,1,1,0,1},{1,2,1,1,1}}};
 const int64_t b[]={1,2,4};
 CodeCurveResult c=code_to_curve_solve(&ir,3,5,&h,b,5);
 if(c.status!=F||!c.dual_verified||c.dim_H1!=1||is_prime_i64(561)||is_prime_i64(6))return false;
 c.cokernel_witness[0]=0;
 if(field_replay(3,5,&h,b,5,c.cokernel_witness,true))return false;
 Pt2i line[]={{0,0},{1,0},{2,0},{1,0}};
 PriceResult pr=exact_hull_tensor_price(&ir,line,4,2,4);
 if(pr.status!=T||pr.hull_vertices!=2||pr.lo!=pr.den||pr.hi!=pr.den||
    exact_hull_tensor_price(&ir,line,4,2,1).status!=F)return false;
 RatMat x,y,a;mat_zero(&x);mat_zero(&y);
 const int64_t w[]={0,1,2,3,4,5,6,7};
 x.m[0][1]=(Rat){1,1};y.m[1][2]=(Rat){1,1};x.m[2][3]=(Rat){1,1};
 if(exact_boundary_curvature_solve(&ir,4,&x,&y,w).status!=F)return false;
 a=x;a.m[1][2]=(Rat){1,1};
 if(matrix_fixed_point(&ir,4,&a,w,MC_MODE_LINEAR_ORDER2).status!=U||
    matrix_fixed_point(&ir,4,&a,w,(MCMode)99).status!=F)return false;
 a.m[2][0]=(Rat){1,1};
 return matrix_fixed_point(&ir,4,&a,w,MC_MODE_EXACT_HPL).status==F;
}
static inline K3Status kernel_run(const IntentRoot *ir,const KernelInput *in,Bundle *out){
 /* out must be writable and disjoint from inputs. */
 if(!out)return F;
 *out=(Bundle){0};
 if(!in||!intent_validate(ir,127))return F;
 if(!controls())return U;
 Bundle b;
 b.glue=right_diagram_glue(ir,in->slots,in->count,in->modulus,in->fuel);
 b.code=code_to_curve_solve(ir,in->rows,in->cols,in->matrix,in->rhs,in->prime);
 b.price=exact_hull_tensor_price(ir,in->points,in->point_count,in->grid,in->alphabet);
 b.curvature=exact_boundary_curvature_solve(ir,in->dimension,in->x,in->y,in->weights);
 K3Status s=k3_and(k3_and(b.glue.status,b.code.status),k3_and(b.price.status,b.curvature.status));
 if(s!=T)return s;
 if(!intent_validate(ir,127)||!b.glue.witness_verified||!b.code.primal_verified)return U;
 *out=b;return T;
}
#ifdef RDK_TEST_MAIN
#define TEST(expr) do {if(!(expr)){fprintf(stderr,"fail at %d: %s\n",__LINE__,#expr);return 1;}}while(0)
static int adversarial(void){
 const IntentRoot ir=intent_create_exemplar();
 IntentRoot bad=ir;
 for(unsigned bit=0;bit<32;bit++){
  bad=ir;bad.invariant_mask^=UINT32_C(1)<<bit;
  bad.seal_fnv1a=intent_compute_seal(&bad);
  TEST(!intent_validate(&bad,0));
 }
 for(size_t j=0;j<64;j++){
  bad=ir;bad.objective_id[j]^=1;
  bad.seal_fnv1a=intent_compute_seal(&bad);
  TEST(!intent_validate(&bad,127));
 }
 bad=ir;bad.seal_fnv1a++;
 TEST(!intent_validate(&bad,127)&&!intent_validate(NULL,0)&&!intent_validate(&ir,128));
 bad=ir;bad.require_negative_controls=false;bad.seal_fnv1a=intent_compute_seal(&bad);
 TEST(!intent_validate(&bad,127));
 bad=ir;bad.forbid_unresolved_coercion=false;bad.seal_fnv1a=intent_compute_seal(&bad);
 TEST(!intent_validate(&bad,127));
 for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)
  TEST((k3_and((K3Status)i,(K3Status)j)==T)==(i==2&&j==2));
 Rat t={0,1};
 const i128 low=-(i128)(((u128)1<<127)-1)-1;
 TEST(rat_make(low,low,&t)&&rat_eq(t,(Rat){1,1}));
 TEST(!rat_make(low,-1,&t)&&!rat_make(1,0,&t)&&!rat_make(1,1,NULL));
 TEST(!rat_valid((Rat){0,2})&&!rat_valid((Rat){1,-1}));
 TEST(!rat_sub((Rat){INT64_MIN,1},(Rat){1,1},&t));
 TEST(rat_add((Rat){INT64_MIN,1},(Rat){INT64_MAX,1},&t)&&t.num==-1);
 TEST(!rat_mul((Rat){1,0},t,&t)&&!rat_add(t,t,NULL));
 ModuleSlot m[2]={0};
 TEST(right_diagram_glue(&ir,m,2,5,1).status==F);
 m[0].n_props=17;
 TEST(right_diagram_glue(&ir,m,1,5,1).status==F);
 m[0].n_props=1;
 TEST(right_diagram_glue(&ir,m,1,5,1).status==F);
 m[0].props[0]=(LocalProp){1,{-1},{1,1}};m[1]=m[0];m[1].props[0].phi[0]=4;
 TEST(right_diagram_glue(&bad,m,2,5,2).status==F);
 TEST(right_diagram_glue(&ir,m,17,5,2).status==F);
 TEST(right_diagram_glue(&ir,m,0,5,2).status==F);
 TEST(right_diagram_glue(&ir,NULL,1,5,2).status==F);
 TEST(right_diagram_glue(&ir,m,1,1,2).status==F);
 TEST(right_diagram_glue(&ir,m,1,5,0).status==U);
 GluingResult g=right_diagram_glue(&ir,m,2,5,2);
 TEST(g.status==T&&g.best_phi[0]==4);
 TEST(!verify_gluing_witness(m,2,0,&g)&&!verify_gluing_witness(NULL,1,5,&g));
 g.best_choice[1]=16;TEST(!verify_gluing_witness(m,2,5,&g));
 g.best_choice[1]=0;g.best_mask=0;TEST(!verify_gluing_witness(m,2,5,&g));
 g.best_mask=1;g.best_cost.num=3;TEST(!verify_gluing_witness(m,2,5,&g));
 for(int64_t p=0;p<=10000;p++){
  bool expected=p>=2;
  for(int64_t d=2;d*d<=p;d++)if(p%d==0)expected=false;
  TEST(is_prime_i64(p)==expected);
 }
 TEST(!is_prime_i64(INT64_MAX)&&!is_prime_i64(INT64_C(341550071728321)));
 IntMat h={0};int64_t rhs[32]={0};
 TEST(code_to_curve_solve(&bad,2,2,&h,rhs,2).status==F);
 TEST(code_to_curve_solve(&ir,33,1,&h,rhs,2).status==F);
 TEST(code_to_curve_solve(&ir,1,33,&h,rhs,2).status==F);
 TEST(code_to_curve_solve(&ir,1,1,&h,rhs,561).status==F);
 TEST(code_to_curve_solve(&ir,0,1,NULL,NULL,2).status==F);
 for(int64_t p=2;p<=3;p++){
  for(int64_t z=0;z<p*p*p*p*p*p;z++){
   int64_t q=z;
   for(size_t i=0;i<2;i++){
    for(size_t j=0;j<2;j++){h.m[i][j]=q%p;q/=p;}
    rhs[i]=q%p;q/=p;
   }
   size_t hits=0;
   for(int64_t x=0;x<p;x++)for(int64_t y=0;y<p;y++)
    if((h.m[0][0]*x+h.m[0][1]*y-rhs[0])%p==0&&
       (h.m[1][0]*x+h.m[1][1]*y-rhs[1])%p==0)hits++;
   CodeCurveResult r=code_to_curve_solve(&ir,2,2,&h,rhs,p);
   TEST(hits?(r.status==T&&r.primal_verified):(r.status==F&&r.dual_verified));
   TEST(r.rank_H<=2&&r.dim_H0==2-r.rank_H&&r.dim_H1==r.dim_H0);
  }
 }
 memset(&h,0,sizeof h);
 for(size_t i=0;i<32;i++){h.m[i][31-i]=-1;rhs[i]=INT64_MIN;}
 TEST(code_to_curve_solve(&ir,32,32,&h,rhs,INT64_C(2305843009213693951)).status==T);
 Pt2i pts[64]={{0,0}};
 TEST(exact_hull_tensor_price(&ir,pts,64,1,2).hull_vertices==1);
 TEST(exact_hull_tensor_price(&ir,pts,65,1,2).status==F);
 TEST(exact_hull_tensor_price(&ir,pts,1,0,2).status==F);
 TEST(exact_hull_tensor_price(&ir,NULL,1,1,2).status==F);
 TEST(exact_hull_tensor_price(&bad,pts,1,1,2).status==F);
 TEST(root128(~(u128)0)==UINT64_MAX);
 RatMat a,b,c;mat_zero(&a);mat_zero(&b);mat_zero(&c);
 const int64_t w[8]={0,1,2,3,4,5,6,7};
 TEST(!mat_mul_rat(9,&a,&b,&c)&&!mat_mul_rat(1,NULL,&b,&c));
 TEST(verify_flat(&bad,3,&a,&b,&c,w)==F);
 TEST(verify_flat(&ir,9,&a,&b,&c,w)==F);
 TEST(verify_flat(&ir,3,&a,&b,&c,NULL)==F);
 a.m[0][1]=(Rat){INT64_MAX,1};b.m[1][2]=(Rat){2,1};
 TEST(exact_boundary_curvature_solve(&ir,3,&a,&b,w).status==U);
 a.m[0][1]=(Rat){1,1};
 TEST(verify_flat(&ir,3,&a,&b,&c,w)==F);
 c.m[0][2]=(Rat){2,1};TEST(verify_flat(&ir,3,&a,&b,&c,w)==T);
 b.m[2][3]=(Rat){1,1};TEST(verify_flat(&ir,4,&a,&b,&c,w)==F);
 a.m[0][1]=(Rat){1,0};TEST(verify_flat(&ir,3,&a,&b,&c,w)==F);
 Bundle out;
 TEST(kernel_run(&ir,NULL,&out)==F&&kernel_run(&ir,NULL,NULL)==F);
 return 0;
}
static int limits_suite(void){
 const IntentRoot ir=intent_create_exemplar();
 ModuleSlot v[16]={0};
 for(size_t i=0;i<16;i++){
  v[i].n_props=1;
  v[i].props[0]=(LocalProp){UINT16_MAX,{INT64_MIN},{-1,1}};
 }
 GluingResult g=right_diagram_glue(&ir,v,16,INT64_MAX,16);
 TEST(g.status==T&&g.steps_used==16&&g.best_cost.num==-16&&g.best_phi[0]==INT64_MAX-1);
 for(size_t i=0;i<16;i++){
  v[i].n_props=16;
  for(size_t j=1;j<16;j++)v[i].props[j]=v[i].props[0];
 }
 g=right_diagram_glue(&ir,v,16,INT64_MAX,SIZE_MAX);
 TEST(g.status==U&&!g.has_best&&!g.witness_verified&&g.steps_used==RDK_CAP);
 v[0].props[15].local_cost=(Rat){-5,1};
 g=right_diagram_glue(&ir,v,1,2,16);
 TEST(g.status==T&&g.best_choice[0]==15&&g.best_cost.num==-5&&g.valid_count==16);
 g.best_cost.den=0;
 TEST(!verify_gluing_witness(v,1,2,&g));
 IntMat h={0};int64_t b[32]={0};
 TEST(code_to_curve_solve(&ir,32,32,&h,b,2).rank_H==0);
 TEST(!field_replay(1,1,&h,b,2,NULL,false));
 TEST(!field_replay(1,1,&h,b,4,b,false));
 TEST(!field_replay(1,1,&h,b,2,b,true));
 b[1]=-1;
 TEST(!field_replay(2,2,&h,b,2,b,false));
 const Pt2i diag[]={{0,0},{1,1}};
 PriceResult q=exact_hull_tensor_price(&ir,diag,2,1,UINT64_MAX);
 TEST(q.status==T&&q.lo*q.lo<2*q.den*q.den&&q.hi*q.hi>2*q.den*q.den);
 RatMat x,y,z;mat_zero(&x);mat_zero(&y);mat_zero(&z);
 int64_t w[8]={0,1,2,3,4,5,6,7};
 TEST(matrix_fixed_point(&ir,1,&x,w,MC_MODE_EXACT_HPL).status==T);
 TEST(matrix_fixed_point(&ir,0,&x,w,MC_MODE_EXACT_HPL).status==F);
 TEST(matrix_fixed_point(&ir,9,&x,w,MC_MODE_EXACT_HPL).status==F);
 x.m[0][1]=(Rat){INT64_MAX,1};x.m[1][2]=(Rat){2,1};
 TEST(matrix_fixed_point(&ir,3,&x,w,MC_MODE_EXACT_HPL).status==U);
 TEST(!mat_mul_rat(3,&x,&x,&z));
 TEST(verify_flat(&ir,3,&x,&y,&z,w)==T);
 return 0;
}
int main(void){
 TEST(limits_suite()==0);
 TEST(adversarial()==0);
 const IntentRoot ir=intent_create_exemplar();
 TEST(controls());
 ModuleSlot v[3]={0};v[0].n_props=2;v[1].n_props=2;v[2].n_props=1;
 v[0].props[0]=(LocalProp){3,{1,2},{1,1}};
 v[0].props[1]=(LocalProp){3,{1,4},{1,2}};
 v[1].props[0]=(LocalProp){6,{0,2,3},{1,1}};
 v[1].props[1]=(LocalProp){6,{0,0,3},{1,4}};
 v[2].props[0]=(LocalProp){5,{1,0,3},{1,1}};
 const IntMat h={.m={{1,1,0,1,0},{0,1,1,0,1},{1,0,1,1,1}}};
 const int64_t b[]={3,4,2},w[]={0,1,2,3,4,5,6,7};
 Pt2i tri[]={{0,0},{1000000,0},{500000,866025}};
 RatMat x,y,a;mat_zero(&x);mat_zero(&y);mat_zero(&a);
 x.m[0][1]=(Rat){2,1};y.m[1][2]=(Rat){3,1};
 KernelInput in={v,3,5,100,&h,3,5,b,5,tri,3,1000000,2,&x,&y,w,3};
 Bundle out;
 TEST(kernel_run(&ir,&in,&out)==T);
 TEST(out.glue.valid_count==1&&out.glue.best_cost.num==3);
 TEST(out.code.genus_g==3&&out.code.rank_H==3&&out.code.dim_H0==2);
 TEST(out.price.hull_vertices==3&&out.price.lo*10000>14999*out.price.den&&
      out.price.hi*10000<15001*out.price.den);
 TEST(out.curvature.eta.m[0][2].num==6);
 out.glue.best_phi[0]=2;
 TEST(!verify_gluing_witness(v,3,5,&out.glue));
 out.code.sol[0]=(out.code.sol[0]+1)%5;
 TEST(!field_replay(3,5,&h,b,5,out.code.sol,false));
 in.prime=(INT64_C(1)<<61)-1;
 TEST(kernel_run(&ir,&in,&out)==T);
 in.fuel=1;
 TEST(kernel_run(&ir,&in,&out)==U&&!out.glue.has_best&&!out.code.primal_verified);
 for(size_t j=0;j<7;j++)a.m[j][j+1]=(Rat){1,1};
 TEST(matrix_fixed_point(&ir,3,&a,w,MC_MODE_LINEAR_ORDER2).status==T);
 FixedPointResult fp=matrix_fixed_point(&ir,8,&a,w,MC_MODE_EXACT_HPL);
 TEST(fp.status==T&&fp.eta.m[0][5].num==-14&&fp.eta.m[0][7].num==-132);
 Pt2i extreme[]={{INT64_MIN,INT64_MIN},{INT64_MAX,INT64_MIN},
                 {INT64_MAX,INT64_MAX},{INT64_MIN,INT64_MAX}};
 PriceResult pr=exact_hull_tensor_price(&ir,extreme,4,1,2);
 u128 target=(u128)2*UINT64_MAX*pr.den;
 TEST(pr.status==T&&pr.hull_vertices==4&&pr.lo<=target&&target<=pr.hi);
 TEST(intent_validate(&ir,127));
 puts("PASS: controls, resource caps, 793 GF systems, 10001 prime inputs, hull, fixed point, DGA and aggregate gate");
 puts("Restricted kernel self-test passed");return 0;
}
#endif
#undef F
#undef U
#undef T
