export function make() {
	const o2 = { q: 3 };
	const o1 = { n: 8, m: 1, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o0 };
}
