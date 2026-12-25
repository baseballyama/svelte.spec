export function make() {
	const o7 = { q: 6 };
	const o6 = { n: 9, m: 6, p: o7 };
	const o5 = { q: 5 };
	const o4 = { n: 5, m: 6, p: o5 };
	const o3 = [o4, o6];
	const o2 = { q: 2 };
	const o1 = { n: 8, m: 3, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o3 };
}
