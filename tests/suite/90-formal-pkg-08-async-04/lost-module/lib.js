export async function g0(P, get) {
	let r = 0;
	r += get.s0();
	r += await P(1);
	r += get.s1();
	return r;
}
