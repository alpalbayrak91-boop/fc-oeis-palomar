\\ SPDX-License-Identifier: MIT
\\ KONU-3 FLEX-202612150336-2A4D51: PARI/GP Independent Engine Verification

digit_sum10(n) = my(d=digits(n, 10)); sum(i=1, #d, d[i]);
pfds10(n) = {
  if(n <= 1, return(0));
  my(f=factor(n));
  sum(i=1, matsize(f)[1], f[i,2] * digit_sum10(f[i,1]));
};
is_smith10(n) = (n > 1) && !isprime(n) && (digit_sum10(n) == pfds10(n));

smith_list = select(is_smith10, [2..1000]);
if(#smith_list != 49, quit(1));
if(smith_list[1..8] != [4, 22, 27, 58, 85, 94, 121, 166], quit(1));
if(smith_list[49] != 985, quit(1));

check_mcdaniel() = {
  my(reps_c = [1, 15, 2, 3, 4, 5, 8], reps_s = [0, 8, 2, 3, 4, 5, 6]);
  for(k=1, 12,
    my(base = 10^(6*k) - 1, pf_base = pfds10(base), D = 54*k - pf_base, rem = D % 7);
    if(D < 22, quit(1));
    my(c = reps_c[rem + 1], sc = reps_s[rem + 1], r = (D - sc) / 7, Nk = c * base * 10^r);
    if(!is_smith10(Nk), quit(1));
    if(digit_sum10(Nk) != 54*k, quit(1));
  );
  return(12);
};
if(check_mcdaniel() != 12, quit(1));

f21_mul(a, b) = my(xa=a[1], ya=a[2], xb=b[1], yb=b[2], mult=(2^ya)%7); [(xa + mult * xb) % 7, (ya + yb) % 3];
f21_inv(a) = my(xa=a[1], ya=a[2], yi=(3-ya)%3, mult=(2^yi)%7); [((-mult * xa) % 7 + 7) % 7, yi];
check_f21() = {
  my(elems = [], classes = []);
  for(x=0, 6, for(y=0, 2, elems = concat(elems, [[x, y]])));
  for(i=1, #elems,
    my(g=elems[i], orb=Set(vector(#elems, j, my(h=elems[j]); f21_mul(f21_mul(h, g), f21_inv(h)))));
    classes = setunion(classes, Set([orb]));
  );
  if(#elems != 21 || #classes != 5 || (21 - #classes) % 16 != 0, quit(1));
  return(#classes);
};

h27_mul(a, b) = [(a[1]+b[1])%3, (a[2]+b[2])%3, (a[3]+b[3]+a[1]*b[2])%3];
h27_inv(a) = [(3-a[1])%3, (3-a[2])%3, ((a[1]*a[2]-a[3])%3+3)%3];
check_h27() = {
  my(elems = [], classes = []);
  for(x=0, 2, for(y=0, 2, for(z=0, 2, elems = concat(elems, [[x, y, z]])))) ;
  for(i=1, #elems,
    my(g=elems[i], orb=Set(vector(#elems, j, my(h=elems[j]); h27_mul(h27_mul(h, g), h27_inv(h)))));
    classes = setunion(classes, Set([orb]));
  );
  if(#elems != 27 || #classes != 11 || (27 - #classes) % 16 != 0, quit(1));
  return(#classes);
};

c9c3_mul(a, b) = my(xa=a[1], ya=a[2], xb=b[1], yb=b[2], mult=(4^ya)%9); [(xa + mult * xb) % 9, (ya + yb) % 3];
c9c3_inv(a) = my(xa=a[1], ya=a[2], yi=(3-ya)%3, mult=(4^yi)%9); [((-mult * xa) % 9 + 9) % 9, yi];
check_c9c3() = {
  my(elems = [], classes = []);
  for(x=0, 8, for(y=0, 2, elems = concat(elems, [[x, y]])));
  for(i=1, #elems,
    my(g=elems[i], orb=Set(vector(#elems, j, my(h=elems[j]); c9c3_mul(c9c3_mul(h, g), c9c3_inv(h)))));
    classes = setunion(classes, Set([orb]));
  );
  if(#elems != 27 || #classes != 11 || (27 - #classes) % 16 != 0, quit(1));
  return(#classes);
};

cf21 = check_f21();
ch27 = check_h27();
cc9c3 = check_c9c3();

is_nondiv_vec(A) = {
  for(i=1, #A,
    my(a = A[i], mask = 0, full = (1 << a) - 1);
    for(j=1, #A,
      if(i != j,
        my(r = A[j] % a, sh = bitand(bitor(mask << r, mask >> (a - r)), full));
        mask = bitor(bitor(mask, sh), 1 << r);
        if(bittest(mask, 0), return(0));
      );
    );
  );
  return(1);
};

bestF = 0;
dfs_e131(cur, chosen) = {
  if(#chosen > bestF, bestF = #chosen);
  if(#chosen + cur <= bestF, return());
  forstep(x=cur, 1, -1,
    if(#chosen + x <= bestF, break());
    my(cand = concat(chosen, [x]));
    if(is_nondiv_vec(cand), dfs_e131(x - 1, cand));
  );
};

e131_vals = vector(26, N, bestF = 0; dfs_e131(N, []); bestF);
expected_26 = [1,1,2,2,2,2,3,3,3,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5];
if(e131_vals != expected_26, quit(1));

print("PARIGP_P14_COI0_OK smith1000=49 mcdaniel_k1_12=12 f21=", cf21, " h27=", ch27, " c9c3=", cc9c3, " e131_1_26=", e131_vals);
quit(0);
