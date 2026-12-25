export function make() {
	const o1 = { n: 4, m: 6 };
	const o2 = { n: 6, m: 2 };
	const o0 = [o1, o2];
	const o4 = { sel: o1 };
	const o3 = [o4];
	const o5 = { n: 2, m: 5 };
	const o6 = { n: 3, m: 3 };
	return { opts: o0, rows: o3, other: o5, out: o6 };
}
