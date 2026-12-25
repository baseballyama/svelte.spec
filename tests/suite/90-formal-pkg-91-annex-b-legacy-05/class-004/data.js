export function make() {
	const o5 = { q: 5 };
	const o4 = { n: 6, m: 9, p: o5 };
	const o3 = { q: 1 };
	const o2 = { n: 1, m: 5, p: o3 };
	const o1 = [o2, o4];
	const o0 = { items: o1, t: 1 };
	return { Store: o0 };
}
