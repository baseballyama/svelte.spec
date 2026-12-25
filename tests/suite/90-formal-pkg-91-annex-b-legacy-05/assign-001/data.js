export function make() {
	const o2 = { q: 4 };
	const o1 = { n: 1, m: 6, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o0 };
}
