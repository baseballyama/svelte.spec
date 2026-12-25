export function make() {
	const o3 = { q: 6 };
	const o2 = { n: 9, m: 4, p: o3 };
	const o1 = [o2];
	const o0 = { items: o1, t: 6 };
	return { Store: o0 };
}
