export function make() {
	const o2 = { q: 8 };
	const o1 = { n: 8, m: 5, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}

const data = make();
export const a = data.a;
