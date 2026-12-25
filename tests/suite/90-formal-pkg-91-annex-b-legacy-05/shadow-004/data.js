export function make() {
	const o7 = { q: 4 };
	const o6 = { n: 7, m: 3, p: o7 };
	const o5 = { q: 3 };
	const o4 = { n: 4, m: 3, p: o5 };
	const o3 = [o4, o6];
	const o2 = { q: 3 };
	const o1 = { n: 2, m: 5, p: o2 };
	const o0 = [o1];
	return { a: o0, b: o3 };
}
