export function make() {
	const o5 = { q: 9 };
	const o4 = { n: 6, m: 2, p: o5 };
	const o3 = { q: 5 };
	const o2 = { n: 3, m: 1, p: o3 };
	const o1 = [o2, o4];
	const o0 = { items: o1, t: 3 };
	return { Store: o0 };
}
