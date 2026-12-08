//! Round constants of the two Poseidon2 permutations over Goldilocks (width 8, S-box x^7,
//! 4 + 4 full rounds, 22 partial rounds) that wqc-sv-stark uses, written out (zk-STARK.md §6.4).
//!
//! They were first drawn from `rand` generators, but `rand` promises neither its generators
//! nor its sampling across versions. A table keeps the permutation, and with it every leaf
//! digest, sampling draw, proof and SNARK key, the same in every build.

/// The leaf permutation's first four full rounds: the leaf AIR, the terminal digest and the
/// sampling PRF. Drawn once from `SmallRng::seed_from_u64(7)` under rand 0.10.3.
pub const LEAF_BEGINNING_FULL: [[u64; 8]; 4] = [
    [
        0x0e2c1a002aae913d,
        0x2c0fc8ddfa4e9e14,
        0xb7b311b3b0d45872,
        0x6d5d9f6a6318013c,
        0xf6b263f2f5790376,
        0x77385b627c22c489,
        0xb951f9b3621ea380,
        0x54705b5adc01e528,
    ],
    [
        0xfb797f4d139c03dd,
        0x12c2b9fdd9c111ed,
        0x1d3ee9ebb9571239,
        0x2c061aa41969ae7e,
        0xbbdbdf062e10c409,
        0x1cf3305d746a1ca7,
        0x7ea068f1c1c8824f,
        0x18e718927f54e75b,
    ],
    [
        0x29ae2b86cc1365e5,
        0x2f36ae4712c2aabe,
        0x1c2503d28c43d52b,
        0xca3959f6a3c6b39c,
        0xacf56b1fbeddbdf4,
        0x6aa99e6b5e55f254,
        0xcae4e13a01e20963,
        0x87e6d626f22341b2,
    ],
    [
        0xd7c7fc5d5daafb0e,
        0x017b70beb6f81a0c,
        0x016319a0b87a7819,
        0x1edc5ff1a2b08acd,
        0x62812fd26c706e7f,
        0x492d307ed802cc43,
        0xcd9910de6a7d1f80,
        0x15442e144b8d2440,
    ],
];

/// The leaf permutation's 22 partial rounds.
pub const LEAF_PARTIAL: [u64; 22] = [
    0x81f1131db7642c03,
    0xd5427ada7d5fce8c,
    0x574fb3dd612fb6b1,
    0x9e0fbee184e17741,
    0x40c43f939208be41,
    0x964ea26ab80f31b4,
    0xd6640864a2a783bf,
    0xbd7f97da35f7c249,
    0xf951023b538364f7,
    0x9e15b99abb809346,
    0x0f7d79ada09c69bf,
    0x663d6da979f32084,
    0x2495f392bb18ce79,
    0x94bd1e281e494cb9,
    0x4f036a72d2679a9b,
    0x16b50822fde2e074,
    0x4c28581ef0353a09,
    0xd90a9b189cdc5cfb,
    0x0e025347771518d6,
    0x881b8bcd35bf0782,
    0x383ac068c50c1336,
    0xf1d5689477ac928b,
];

/// The leaf permutation's last four full rounds.
pub const LEAF_ENDING_FULL: [[u64; 8]; 4] = [
    [
        0x90ed3284d75b8dfb,
        0xd12e725accfb87e4,
        0x2e3fcd9a801d79ee,
        0x49f83c0ef784e449,
        0xf6d804ef2b57a3ef,
        0x6015050b86496c79,
        0x2bb0604156e5cb6e,
        0xb7d777e88440f754,
    ],
    [
        0x136b88f0bd68d7cf,
        0xe11e46a8cab0f9e3,
        0xaafbb67f3a68fb91,
        0x4b259620efee7af6,
        0x303bf97101a628c4,
        0x3a45589d29549ff2,
        0xc0bc6571f0476d6f,
        0x0c7a43e44f3936ba,
    ],
    [
        0x89f4eaa3be62c045,
        0xa49fd8d7d6d75e1a,
        0xb9c1eec12b1cdcbc,
        0xda6c615fde9f8b8d,
        0x876bb9cf0574963a,
        0xd75126ffaff1ff65,
        0x35f374369f7748e0,
        0xfe23d399b9d0d6ae,
    ],
    [
        0x74a1d1c55a7b0df2,
        0x39427f8b58761f25,
        0xdf42bf9d237905ea,
        0x7808da0c5666d455,
        0x6fa2d56ec8fff1f7,
        0xcc37de171b69aba9,
        0x7d886078d1bffdcf,
        0x6e2a6c6d90705c1c,
    ],
];

/// The recursion permutation's first four full rounds: Plonky3-recursion's
/// `fixed_goldilocks_poseidon2_8`, which the SNARK computes. Drawn there from
/// `Xoshiro256PlusPlus::seed_from_u64(1)` under rand 0.10.3.
pub const RECURSION_INITIAL: [[u64; 8]; 4] = [
    [
        0xcfc5d07f6f03c29b,
        0xbf424132963fe08d,
        0x19a37d5757aaf520,
        0xbf08119f05cd56d6,
        0x2f47184b86186fa4,
        0x97299fcae7202345,
        0xfca3c79508f41507,
        0x85fea5c90363f221,
    ],
    [
        0x18bae5b30d334bd0,
        0x226113c9f026ec16,
        0xeb9e0ef9dccfe649,
        0x57efaedd9f6cffb3,
        0x128ae2d5697640d6,
        0x65033a4eee505049,
        0x16e9453ed54a88ba,
        0x28065aa8f428a8bb,
    ],
    [
        0x8ea047165f041da2,
        0x791032d9a4f72ef3,
        0xf53882542839ed9e,
        0xa46adeb140800f4a,
        0x439401c53ed0d70b,
        0xcb3fb2f0cfd1060a,
        0x28a2232958e06eeb,
        0x69d8ec3a36a7ffa4,
    ],
    [
        0x3cd9741a15d0a26b,
        0x9a4ebf2d376dba70,
        0x2f27c4c8cc76f56a,
        0xfb68dacb355a2892,
        0x9c77729184aa08f8,
        0xbae7a269e5248e36,
        0x97f3078dc02e78af,
        0xa646c7e95f6ed1df,
    ],
];

/// The recursion permutation's last four full rounds.
pub const RECURSION_TERMINAL: [[u64; 8]; 4] = [
    [
        0x81df0abdf578c676,
        0x9ecd7c9da746b5fd,
        0xf44a5948aaf0b536,
        0x52b44e313e400271,
        0x1bb5f30cc31948fd,
        0xbbf833184be068ea,
        0xe70e2ead13b404f4,
        0xb115c91c2095ae67,
    ],
    [
        0x78672edc8b5acacc,
        0x7fbb09eab8d1b4d7,
        0x631f1cdf5e4e66ed,
        0xceb9764e32a5c00e,
        0x91e7fea40602fe82,
        0x986364e157c36241,
        0xa03a545afe1dcc87,
        0x3316b8517edb39ec,
    ],
    [
        0x1588ceb81a667937,
        0x0f1fd6f5d7e6580c,
        0xbebadfa444a52451,
        0x91a83dd36f6f1f3d,
        0x4faf0f08137610fe,
        0x27be839411909013,
        0x6f4de38408d73bc7,
        0x7d5227eccb8e066a,
    ],
    [
        0x3859a14d6b884869,
        0x42cb0b2b0c27cb53,
        0x65278361202136df,
        0x1524403382bbb7c2,
        0x2cab33c6c2ce2ee9,
        0x763a9a9b5976a28f,
        0xd811a286f4041273,
        0x5ca3764bbdf7fb18,
    ],
];

/// The recursion permutation's 22 partial rounds.
pub const RECURSION_INTERNAL: [u64; 22] = [
    0xb8417304fbde6f9e,
    0xdeceaf7add40e07e,
    0xdfb055c1887569fa,
    0xacc7cce2cbe2f945,
    0x29de6f554de937d3,
    0x8c4319b6bbba74e4,
    0x3a010d32e56ce31d,
    0x6ae0e61a43717ed5,
    0xc42237bc0e28cd67,
    0x41198bab0d75994d,
    0x5a51089f8cc891f7,
    0x92438de5a70c111d,
    0x35b90820d9ef15e7,
    0x1d57115feb5561f9,
    0xf924afdce54c175c,
    0x2326d0cd701f6041,
    0x4d964f26d490de19,
    0x93c1c1bc81104e73,
    0x1d8ff0b4499aafa5,
    0x3eb909a5164320dd,
    0xe4dc444c4911c563,
    0x89dec40e1e07ab71,
];
