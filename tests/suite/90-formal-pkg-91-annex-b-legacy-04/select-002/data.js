export function make() {
	const o1 = { n: 2, m: 2 };
	const o2 = { n: 8, m: 3 };
	const o0 = [o1, o2];
	const o4 = { sel: o1 };
	const o3 = [o4];
	const o5 = { n: 9, m: 7 };
	const o6 = { n: 4, m: 4 };
	return { opts: o0, rows: o3, other: o5, out: o6 };
}
