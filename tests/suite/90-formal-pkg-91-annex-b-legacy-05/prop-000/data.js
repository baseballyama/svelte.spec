export function make() {
	const o2 = { q: 8 };
	const o1 = { n: 3, m: 1, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o0 };
}
