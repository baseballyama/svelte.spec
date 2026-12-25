export async function g0(P, get) {
	let r = 0;
	r += await P(1);
	r += get.s0();
	return r;
}

export async function g1(P, get) {
	let r = 0;
	r += await P(2);
	return r;
}
