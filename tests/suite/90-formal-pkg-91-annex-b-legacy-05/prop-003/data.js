export function make() {
	const o5 = { q: 9 };
	const o4 = { n: 1, m: 5, p: o5 };
	const o3 = [o4];
	const o2 = { q: 4 };
	const o1 = { n: 7, m: 3, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o3 };
}
