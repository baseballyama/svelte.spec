export function make() {
	const o1 = { n: 2, m: 7 };
	const o2 = { n: 3, m: 4 };
	const o0 = [o1, o2];
	const o4 = { sel: o1 };
	const o3 = [o4];
	const o5 = { n: 6, m: 1 };
	const o6 = { n: 5, m: 9 };
	return { opts: o0, rows: o3, other: o5, out: o6 };
}
