"""Small algebra demonstrator and exact size calculations for rom-abm-ltf.pdf.

Run with Python 3.10+ and no dependencies. The example uses n=1, a 16-bit
domain and SHAKE256 to stand in for random oracles. It is intentionally
insecure. It implements the scalar, unpruned, full-rate special case in
evaluation coordinates (an invertible change of basis on the input).
It also exercises the shared-products variant with one or two shared levels.
"""
from dataclasses import dataclass
from hashlib import shake_256
from itertools import product
from math import comb, isqrt

def ceil_log2(x):
    return (x - 1).bit_length()

def size_row(n, lam, B, L, h, k, w, g, r, u, v, gc=4, tau=0, shared=0, eta=None):
    """Integer bounds. Failure exponent includes only the uniform block test."""
    assert L % h == 0 and w % gc == 0
    t, q, p = L // h, 1 << w, 1 << r
    assert 1 <= k <= t <= p**h and t >= 2
    assert 0 <= tau < w and 0 <= u < w and 0 <= v < w
    eta = r if eta is None else eta
    assert 1 <= eta <= r and shared >= 0
    S, f = 1 << shared, (r+eta-1)//eta
    assert t % S == 0
    d, m, b = ceil_log2(t), g*n, 1 << ((w-tau+g-1)//g)
    E = (m*(b-1)+n*((1<<tau)-1))*B
    shape = d-shared+h*f*(S-1)*((1<<eta)-1)
    N = shape*E + h*(p-1)*B + n*B*((1<<u)-1) + (1<<v)-1
    assert 2*N < q
    J = 1 + (2*N >> v)
    bits = k*h*r
    loss = bits - n*(w-u) - ceil_log2(J**L)
    if h == 1:
        num, den = (p-1)*(4*N+p), q
    else:
        C = isqrt(h*(1 << (2*h+2)) - 1) + 1
        assert C*N < q
        num, den = ((2*C*p+1)*(2*C*N+C*p+1))**h, q**h
    bad_count = t-k+1
    bad_num = comb(t, bad_count) * num**bad_count
    exp = w*h*bad_count-ceil_log2(bad_num)
    assert den**bad_count == 1 << (w*h*bad_count)
    mc, bc = n*gc, 1 << (w//gc)
    j0 = mc+2*lam
    logW = ceil_log2(2*j0*mc*(bc-1)**2)
    assert ((2*B*(j0+mc+2*lam)+1) << logW) <= q//2
    key_bits = 2*lam + w*(n*mc+d*L*m)
    tag_bits = w*L*h+j0*logW+mc*(w//gc)
    output_bits = n*(w-u)+L*(w-v)
    tree = n*m*(h*f*(S-1)+t//S-1)+L*m*d+shared*m*L*f//2
    return dict(block=h, levels=d, tau=tau, shared=shared, eta=eta,
                input_bits=bits, output_bits=output_bits,
                loss_bits=loss, max_uniform_failure_pow2=-exp,
                key_bits=key_bits, core_bits=tag_bits,
                tree_multiply_adds=tree, including_leaves=tree+n*L*f+L*h, N=N, J=J)

# Tiny instance. There are four data symbols and no redundancy.
q = 1 << 64
p = 16
U, V = 56, 58
base = 1 << 16
B = 1
depth = 2
N = depth*4*(base-1)*B + (p-1)*B + ((1<<U)-1) + (1<<V)-1
W = 1 << 40
D = 4*(base-1)**2
j0 = 20

def rand(label, count, bits):
    width = (bits+7)//8
    raw = shake_256(label.encode()).digest(width*count)
    return tuple(int.from_bytes(raw[i:i+width], 'little') % (1<<bits)
                 for i in range(0, len(raw), width))

def short(label, count):
    # Centered binomial with one pair of bits, supported on {-1,0,1}.
    return tuple((x&1)-(x>>1) for x in rand(label, count, 2))

def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def digits(a):
    return tuple((a >> (16*i)) & (base-1) for i in range(4))

def mag(x):
    return min(x % q, (-x) % q)

def bit(row, level):
    return (row >> (1-level)) & 1

def keygen(tau=0, digit_bits=16):
    secret = short('secret',4)
    A = tuple(rand(f'upper-{j}',4,64) for j in range(2))
    E = tuple(tuple(short(f'err-{j}-{i}',4) for i in range(4)) for j in range(2))
    lower = tuple(tuple(tuple((secret[i]*(A[j][s]-bit(i,j)*(1<<(tau+digit_bits*s)))+E[j][i][s])%q
                              for s in range(4)) for i in range(4)) for j in range(2))
    ch = rand('ch',j0,64)
    R = tuple(rand(f'R-{i}',4,16) for i in range(j0))
    ch2 = tuple((base**s-dot(ch, [row[s] for row in R]))%q for s in range(4))
    return (A,lower,ch,ch2,rand('P',16,64)),secret,R

def binding(ek, aux, y):
    digest = rand(f'digest-{aux}-{y}',16,1)
    return dot(ek[4],digest)

def index(ek, aux, core):
    y,r,l = core
    return (dot(ek[2],r)+dot(ek[3],l)+binding(ek,aux,y))%q

def feature(X):
    return rand(f'V-{X}',1,64)[0]

def response(secret, X):
    return tuple((s*feature(X)+e)%q for s,e in zip(secret,short(f'private-e-{X}',4)))

def lossy_tag(ek, secret, R, aux):
    for attempt in range(9):
        label = f'private-sampler-{aux}-{min(attempt,7)}'
        X = rand(label+'-index',1,64)[0]
        y = response(secret,X)
        if attempt == 8:
            s = (0,)*j0
        else:
            stream = iter(rand(label+'-tape',j0*16,41))
            s = tuple(next((z-D for z in (next(stream) for _ in range(16))
                            if z < W+D),0) for _ in range(j0))
        l = digits((X-dot(ek[2],s)-binding(ek,aux,y))%q)
        r = tuple(si+dot(row,l) for si,row in zip(s,R))
        if all(0<=z<W for z in r):
            assert index(ek,aux,(y,r,l))==X
            return y,r,l
    raise AssertionError('unreachable fallback')

def ordinary_tag(label):
    return rand(label+'-y',4,64),rand(label+'-r',j0,40),rand(label+'-l',4,16)

def evaluator(ek,aux,core):
    A,low = ek[:2]
    val,Y = feature(index(ek,aux,core)),core[0]
    leaves = [(val*a%q,tuple(y*a%q for y in Y)) for a in range(p)]
    def mux(j,z0,z1):
        f = digits((z1[0]-z0[0])%q)
        return ((z0[0]+dot(A[j],f))%q,
                tuple(((z1 if bit(i,j) else z0)[1][i]+dot(low[j][i],f))%q
                      for i in range(4)))
    pairs = {(i,j):mux(1,leaves[i],leaves[j]) for i in range(p) for j in range(p)}
    def evaluate(a):
        top,bot = mux(0,pairs[a[:2]],pairs[a[2:]])
        return (top>>U,)+(tuple(y>>V for y in bot))
    return evaluate

def coefficients(ek,secret,aux,core):
    return tuple((y-f)%q for y,f in zip(core[0],response(secret,index(ek,aux,core))))

def decoder(secret, M, N=N):
    if any(mag(i*m)<=2*N for i in range(1,p) for m in M):
        return None
    def invert(out):
        x = out[0]<<U
        return tuple(next(a for a in range(p) if mag((y<<V)-s*x-m*a)<=N)
                     for y,s,m in zip(out[1:],secret,M))
    return invert

def fast_evaluator(ek, aux, core, levels):
    """Toy specialization with tau=12, b=2**13 and 2-bit chunks."""
    assert levels in (1, 2)
    A, low = ek[:2]
    val,Y = feature(index(ek,aux,core)),core[0]
    def high_digits(x):
        return tuple((x >> (12+13*j)) & 8191 for j in range(4))

    coeff = (val, (4*val) % q)
    maps = []
    for layer in range(levels):
        matrix = tuple(zip(*(high_digits(x) for x in coeff)))
        maps.append(matrix)
        Wl = tuple(dot(A[1-layer], col) % q for col in zip(*matrix))
        coeff = tuple((x-y)%q for x,y in zip(coeff,Wl)) + Wl

    def evaluate(a):
        zs = [(x%4, x//4) for x in a]
        y = [(e*x)%q for e,x in zip(Y,a)]
        for layer,matrix in enumerate(maps):
            j = 1-layer
            for i in range(0,len(zs),2):
                dv = tuple(v-u for u,v in zip(zs[i],zs[i+1]))
                rr = tuple(dot(row,dv) for row in matrix)
                for row in range(i<<layer,(i+2)<<layer):
                    y[row] = (y[row]+dot(low[j][row],rr)) % q
            zs = [zs[i]+zs[i+1] for i in range(0,len(zs),2)]
        xs = [dot(coeff, z)%q for z in zs]
        x = xs[0]
        if levels == 1:
            rr = high_digits((xs[1]-xs[0])%q)
            x = (xs[0]+dot(A[0],rr))%q
            y = [(yi+dot(row,rr))%q for yi,row in zip(y,low[0])]
        return (x>>U,)+tuple(yi>>V for yi in y)
    return evaluate

def exhaustive(levels):
    if levels:
        ek,secret,R = keygen(tau=12, digit_bits=13)
        E = 4*8191 + 4095
        bound_n = N-depth*4*(base-1)*B + E*(2-levels+2*((1<<levels)-1)*3)
        evaluate = lambda ek,aux,c: fast_evaluator(ek,aux,c,levels)
    else:
        ek,secret,R = keygen()
        evaluate, bound_n = evaluator, N
    aux = 'example'
    special = lossy_tag(ek,secret,R,aux)
    assert coefficients(ek,secret,aux,special)==(0,0,0,0)
    for i in range(4096):
        ordinary = ordinary_tag(f'ordinary-{i}')
        inv = decoder(secret,coefficients(ek,secret,aux,ordinary), bound_n)
        if inv is not None:
            break
    else:
        raise AssertionError('no passing example')
    good_eval = evaluate(ek,aux,ordinary)
    bad_eval = evaluate(ek,aux,special)
    good,lossy=set(),set()
    for a in product(range(p),repeat=4):
        out=good_eval(a)
        assert inv(out)==a
        good.add(out)
        image=bad_eval(a)
        assert all(mag((y<<V)-s*(image[0]<<U))<=bound_n for s,y in zip(secret,image[1:]))
        lossy.add(image)
    bound=(q>>U)*(1+((2*bound_n)>>V))**4
    assert len(good)==p**4 and len(lossy)<=bound<p**4
    print(f'Toy branch {i}, {levels} shared levels: recovered {len(good)} inputs. '
          f'Special image size {len(lossy)}, bound {bound}.')

def main():
    for h,k,r in [(1,3008,46),(4,752,41),(8,372,35)]:
        print(size_row(1024,128,128,3072,h,k,128,3,r,48,65))
    print(size_row(1024,128,128,3072,1,3008,128,3,46,48,65,tau=32,shared=4,eta=8))
    print(size_row(1024,128,128,3072,1,3008,128,2,46,48,65,tau=42))
    for levels in (0, 1, 2):
        exhaustive(levels)

if __name__=='__main__':
    main()
