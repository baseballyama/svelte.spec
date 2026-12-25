export function make() {
	const o1 = { n: 3, m: 3 };
	const o2 = { n: 1, m: 8 };
	const o0 = [o1, o2];
	const o4 = { sel: o1 };
	const o3 = [o4];
	const o5 = { n: 1, m: 2 };
	const o6 = { n: 1, m: 9 };
	return { opts: o0, rows: o3, other: o5, out: o6 };
}
