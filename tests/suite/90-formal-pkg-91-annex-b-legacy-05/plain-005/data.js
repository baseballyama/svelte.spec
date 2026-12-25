export function make() {
	const o2 = { q: 1 };
	const o1 = { n: 9, m: 3, p: o2 };
	const o0 = [o1];
	return { a: o0 };
}
