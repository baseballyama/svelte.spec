export function make() {
	const o1 = { n: 1, m: 9 };
	const o2 = { n: 2, m: 7 };
	const o0 = [o1, o2];
	const o3 = { n: 9, m: 3 };
	const o4 = { n: 3, m: 2 };
	return { opts: o0, sel: o1, other: o3, out: o4 };
}
