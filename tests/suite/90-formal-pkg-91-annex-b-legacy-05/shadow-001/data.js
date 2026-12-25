export function make() {
	const o12 = { q: 5 };
	const o11 = { n: 7, m: 3, p: o12 };
	const o10 = { q: 9 };
	const o9 = { n: 5, m: 7, p: o10 };
	const o8 = [o9, o11];
	const o7 = { t: 7, items: o8 };
	const o6 = { q: 8 };
	const o5 = { n: 7, m: 3, p: o6 };
	const o4 = { q: 2 };
	const o3 = { n: 6, m: 5, p: o4 };
	const o2 = [o3, o5];
	const o1 = { t: 8, items: o2 };
	const o0 = [o1, o7];
	return { a: o0, b: o0, z: 9, w: 7 };
}
