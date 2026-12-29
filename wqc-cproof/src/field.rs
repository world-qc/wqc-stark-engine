//! The primes, their fields and the residue arithmetic of the chains.
//!
//! The primes are those below 2^21 with `p ≡ 1 (mod 20)`, largest first: `−1` is a square
//! (the maps `i ↦ ±ι`) and `x^5 − w` is irreducible for `w` a non-fifth power (the extension
//! the challenges lie in). `ι` is the smaller square root of `−1`; `w` the least non-fifth
//! power.
//!
//! Residues are held in `f64`. A product of two is below 2^42, so a sum of 2^11 of them is
//! below 2^53 and exact in any order; matrix products sum in chunks of [`KC`] and reduce.

use std::sync::OnceLock;

/// Coordinates of an element of `F_{p^5}`, lowest first.
pub const E: usize = 5;
pub type X = [u64; E];

/// Most terms summed exactly before a reduction.
pub const KC: usize = 1 << 11;

/// The primes, largest first.
pub fn primes() -> &'static [u64] {
    static P: OnceLock<Vec<u64>> = OnceLock::new();
    P.get_or_init(|| {
        let n = 1usize << 21;
        let mut sieve = vec![true; n];
        sieve[0] = false;
        sieve[1] = false;
        let mut i = 2;
        while i * i < n {
            if sieve[i] {
                let mut j = i * i;
                while j < n {
                    sieve[j] = false;
                    j += i;
                }
            }
            i += 1;
        }
        (2..n as u64)
            .rev()
            .filter(|&p| sieve[p as usize] && p % 20 == 1)
            .collect()
    })
}

fn pow(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1u64;
    a %= p;
    while e > 0 {
        if e & 1 == 1 {
            r = r * a % p;
        }
        a = a * a % p;
        e >>= 1;
    }
    r
}

/// `F_p` and `F_{p^5} = F_p[x]/(x^5 − w)`.
#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub p: u64,
    pub w: u64,
    pub iota: u64,
}

impl Field {
    pub fn new(p: u64) -> Self {
        let w = (2..p)
            .find(|&w| pow(w, (p - 1) / 5, p) != 1)
            .expect("a non-fifth power");
        // A non-residue g gives ι = ±g^((p−1)/4).
        let g = (2..p)
            .find(|&g| pow(g, (p - 1) / 2, p) == p - 1)
            .expect("a non-residue");
        let r = pow(g, (p - 1) / 4, p);
        Field {
            p,
            w,
            iota: r.min(p - r),
        }
    }

    pub fn inv(&self, a: u64) -> u64 {
        pow(a, self.p - 2, self.p)
    }

    #[inline(always)]
    pub fn add(&self, a: &X, b: &X) -> X {
        std::array::from_fn(|i| {
            let s = a[i] + b[i];
            if s >= self.p {
                s - self.p
            } else {
                s
            }
        })
    }

    #[inline(always)]
    pub fn sub(&self, a: &X, b: &X) -> X {
        std::array::from_fn(|i| {
            if a[i] >= b[i] {
                a[i] - b[i]
            } else {
                a[i] + self.p - b[i]
            }
        })
    }

    #[inline(always)]
    pub fn mul(&self, a: &X, b: &X) -> X {
        let mut lo = [0u64; E];
        let mut hi = [0u64; E];
        for i in 0..E {
            for j in 0..E {
                let t = a[i] * b[j];
                if i + j < E {
                    lo[i + j] += t;
                } else {
                    hi[i + j - E] += t;
                }
            }
        }
        std::array::from_fn(|k| (lo[k] % self.p + (hi[k] % self.p) * self.w) % self.p)
    }

    #[inline(always)]
    pub fn scal(&self, a: &X, s: u64) -> X {
        std::array::from_fn(|i| a[i] * s % self.p)
    }

    pub fn base(&self, v: u64) -> X {
        let mut x = [0u64; E];
        x[0] = v % self.p;
        x
    }

    /// The degree-2 polynomial through `(0, g0), (1, g1), (2, g2)`, at `x`.
    pub fn quad_at(&self, g0: &X, g1: &X, g2: &X, x: &X) -> X {
        let inv2 = self.p.div_ceil(2);
        let xm1 = self.sub(x, &self.base(1));
        let xm2 = self.sub(x, &self.base(2));
        let t0 = self.scal(&self.mul(&self.mul(g0, &xm1), &xm2), inv2);
        let t1 = self.mul(&self.mul(g1, x), &xm2);
        let t2 = self.scal(&self.mul(&self.mul(g2, x), &xm1), inv2);
        self.add(&self.sub(&t0, &t1), &t2)
    }

    /// The eq table of `r` over its `2^|r|` corners, coordinate-major (`out[c · len + i]`).
    /// Bit `j` of corner `i` is coordinate `j` of `r`.
    ///
    /// Each doubling multiplies the table by `r_j`, a fixed element: a 5 × 5 matrix over
    /// `F_p`, applied in f64 (products below 2^42, sums of five below 2^45).
    pub fn eq_table(&self, r: &[X]) -> Vec<f64> {
        let mut t = Vec::new();
        self.eq_into(r, &mut t);
        t
    }

    /// [`Self::eq_table`] into a buffer kept across calls (no zeroing of a large table).
    pub fn eq_into(&self, r: &[X], t: &mut Vec<f64>) {
        let len = 1usize << r.len();
        let pf = self.p as f64;
        // Every entry is written before it is read but each coordinate's first.
        if t.len() < len * E {
            t.resize(len * E, 0.0);
        }
        t.truncate(len * E);
        for c in 0..E {
            t[c * len] = 0.0;
        }
        t[0] = 1.0;
        let mut h = 1usize;
        for ri in r {
            // (t · r)_c = Σ_d m[c][d] · t_d, with m[c][d] = r_{c−d}, or w · r_{c−d+5} below.
            let m: [[f64; E]; E] = std::array::from_fn(|c| {
                std::array::from_fn(|d| {
                    if c >= d {
                        ri[c - d] as f64
                    } else {
                        (self.w * ri[c + E - d] % self.p) as f64
                    }
                })
            });
            let mut lo: Vec<&mut [f64]> = Vec::with_capacity(E);
            let mut hi: Vec<&mut [f64]> = Vec::with_capacity(E);
            for col in t.chunks_mut(len) {
                let (l, u) = col.split_at_mut(h);
                lo.push(l);
                hi.push(&mut u[..h]);
            }
            let pinv = 1.0 / pf;
            let (l0, l1, l2, l3, l4) = (
                &lo[0][..h],
                &lo[1][..h],
                &lo[2][..h],
                &lo[3][..h],
                &lo[4][..h],
            );
            for (mc, out) in m.iter().zip(hi.iter_mut()) {
                let out = &mut out[..h];
                for i in 0..h {
                    let acc = mc[0] * l0[i]
                        + mc[1] * l1[i]
                        + mc[2] * l2[i]
                        + mc[3] * l3[i]
                        + mc[4] * l4[i];
                    // acc < 2^45: the quotient by 1/p is off by at most one.
                    let r = acc - (acc * pinv).floor() * pf;
                    out[i] = if r < 0.0 {
                        r + pf
                    } else if r >= pf {
                        r - pf
                    } else {
                        r
                    };
                }
            }
            for (l, u) in lo.iter_mut().zip(&hi) {
                for (x, &y) in l.iter_mut().zip(u.iter()) {
                    let v = *x - y;
                    *x = if v < 0.0 { v + pf } else { v };
                }
            }
            h *= 2;
        }
    }

    /// `x mod p` for an integer `0 ≤ x < 2^53` held in f64.
    #[inline(always)]
    pub fn reduce(&self, x: f64) -> f64 {
        let pf = self.p as f64;
        let mut r = x - (x / pf).floor() * pf;
        if r < 0.0 {
            r += pf;
        } else if r >= pf {
            r -= pf;
        }
        r
    }

    /// `C = op(A) · B mod p`, column-major, `C` m × n. `A` is m × k with strides
    /// `(rsa, csa)`, `B` k × n with column stride `ldb`. Inputs are residues.
    #[allow(clippy::too_many_arguments)]
    pub fn gemm(
        &self,
        m: usize,
        n: usize,
        k: usize,
        a: &[f64],
        rsa: isize,
        csa: isize,
        b: &[f64],
        ldb: usize,
        c: &mut [f64],
        part: &mut Vec<f64>,
    ) {
        c[..m * n].iter_mut().for_each(|x| *x = 0.0);
        if m == 0 || n == 0 {
            return;
        }
        part.resize(m * n, 0.0);
        let mut k0 = 0;
        while k0 < k {
            let kk = KC.min(k - k0);
            // SAFETY: the offsets stay inside `a` and `b` for the shapes the caller passes.
            unsafe {
                matrixmultiply::dgemm(
                    m,
                    kk,
                    n,
                    1.0,
                    a.as_ptr().offset(k0 as isize * csa),
                    rsa,
                    csa,
                    b.as_ptr().add(k0),
                    1,
                    ldb as isize,
                    0.0,
                    part.as_mut_ptr(),
                    1,
                    m as isize,
                );
            }
            for (x, &y) in c.iter_mut().zip(part.iter()) {
                *x = self.reduce(*x + y);
            }
            k0 += kk;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_prime_pool() {
        let p = primes();
        assert_eq!(p.len(), 19_431);
        assert!(p.windows(2).all(|w| w[0] > w[1]));
        assert!(p.iter().all(|&q| q % 20 == 1 && q < 1 << 21));
    }

    #[test]
    fn iota_and_w() {
        for &p in &primes()[..20] {
            let f = Field::new(p);
            assert_eq!(f.iota * f.iota % p, p - 1);
            assert!(f.iota <= p - f.iota);
            assert_ne!(pow(f.w, (p - 1) / 5, p), 1);
            assert!((2..f.w).all(|v| pow(v, (p - 1) / 5, p) == 1));
        }
    }

    #[test]
    fn the_extension_is_a_field() {
        let f = Field::new(primes()[0]);
        let a: X = [3, 1, 4, 1, 5];
        // a^(p^5 − 1) = 1: square-and-multiply over the extension.
        let e = (f.p as u128).pow(5) - 1;
        let mut r = f.base(1);
        let mut b = a;
        let mut e2 = e;
        while e2 > 0 {
            if e2 & 1 == 1 {
                r = f.mul(&r, &b);
            }
            b = f.mul(&b, &b);
            e2 >>= 1;
        }
        assert_eq!(r, f.base(1));
    }

    #[test]
    fn gemm_reduces_long_sums() {
        let f = Field::new(primes()[0]);
        let (m, n, k) = (3, 2, 5000);
        let a: Vec<f64> = (0..m * k)
            .map(|i| ((i * 7919) as u64 % f.p) as f64)
            .collect();
        let b: Vec<f64> = (0..k * n)
            .map(|i| ((i * 104729 + 3) as u64 % f.p) as f64)
            .collect();
        let mut c = vec![0.0; m * n];
        f.gemm(m, n, k, &a, 1, m as isize, &b, k, &mut c, &mut Vec::new());
        for i in 0..m {
            for j in 0..n {
                let want = (0..k).fold(0u64, |s, q| {
                    (s + a[i + q * m] as u64 * b[q + j * k] as u64 % f.p) % f.p
                });
                assert_eq!(c[i + j * m] as u64, want);
            }
        }
    }
}
