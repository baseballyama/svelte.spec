export function make() {
	const o3 = { q: 5 };
	const o2 = { n: 7, m: 5, p: o3 };
	const o1 = [o2];
	const o0 = { items: o1, t: 8 };
	return { Store: o0 };
}
