export function make() {
	const o2 = { q: 3 };
	const o1 = { n: 6, m: 6, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}
