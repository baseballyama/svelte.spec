export function make() {
	const o7 = { q: 7 };
	const o6 = { n: 3, m: 6, p: o7 };
	const o5 = { q: 5 };
	const o4 = { n: 8, m: 7, p: o5 };
	const o3 = [o4, o6];
	const o2 = { q: 1 };
	const o1 = { n: 8, m: 4, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o3 };
}
