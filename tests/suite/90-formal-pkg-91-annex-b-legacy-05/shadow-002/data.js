export function make() {
	const o2 = { q: 2 };
	const o1 = { n: 6, m: 5, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o0 };
}
