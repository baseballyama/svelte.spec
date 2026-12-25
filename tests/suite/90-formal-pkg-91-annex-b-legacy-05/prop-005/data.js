export function make() {
	const o2 = { q: 3 };
	const o1 = { n: 9, m: 8, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}
