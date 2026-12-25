export function make() {
	const o2 = { q: 3 };
	const o1 = { n: 1, m: 4, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}
