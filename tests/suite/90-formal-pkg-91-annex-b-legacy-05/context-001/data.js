export function make() {
	const o6 = { q: 9 };
	const o5 = { n: 3, m: 1, p: o6 };
	const o4 = { q: 2 };
	const o3 = { n: 8, m: 9, p: o4 };
	const o2 = [o3, o5];
	const o1 = { t: 9, items: o2 };
	const o0 = [o1];
	return { a: o0 };
}
