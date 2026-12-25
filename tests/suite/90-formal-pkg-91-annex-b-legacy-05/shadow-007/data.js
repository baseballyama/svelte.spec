export function make() {
	const o4 = { q: 6 };
	const o3 = { n: 9, m: 8, p: o4 };
	const o2 = [o3];
	const o1 = { t: 9, items: o2 };
	const o0 = [o1];
	return { a: o0, z: 6, w: 4 };
}
