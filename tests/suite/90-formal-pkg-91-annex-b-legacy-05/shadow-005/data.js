export function make() {
	const o15 = { q: 1 };
	const o14 = { n: 2, m: 1, p: o15 };
	const o13 = { q: 3 };
	const o12 = { n: 9, m: 7, p: o13 };
	const o11 = [o12, o14];
	const o10 = { t: 5, items: o11 };
	const o9 = [o10];
	const o8 = { q: 9 };
	const o7 = { n: 5, m: 8, p: o8 };
	const o6 = [o7];
	const o5 = { t: 7, items: o6 };
	const o4 = { q: 1 };
	const o3 = { n: 8, m: 7, p: o4 };
	const o2 = [o3];
	const o1 = { t: 3, items: o2 };
	const o0 = [o1, o5];
	return { a: o0, b: o9, z: 2, w: 1 };
}
