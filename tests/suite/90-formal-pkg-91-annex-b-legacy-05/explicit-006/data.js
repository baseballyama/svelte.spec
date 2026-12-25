export function make() {
	const o2 = { q: 8 };
	const o1 = { n: 7, m: 8, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o0 };
}
