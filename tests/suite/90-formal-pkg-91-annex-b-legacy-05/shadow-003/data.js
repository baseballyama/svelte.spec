export function make() {
	const o23 = { q: 4 };
	const o22 = { n: 3, m: 8, p: o23 };
	const o21 = [o22];
	const o20 = { t: 7, items: o21 };
	const o19 = { q: 3 };
	const o18 = { n: 9, m: 9, p: o19 };
	const o17 = { q: 8 };
	const o16 = { n: 2, m: 7, p: o17 };
	const o15 = [o16, o18];
	const o14 = { t: 2, items: o15 };
	const o13 = [o14, o20];
	const o12 = { q: 6 };
	const o11 = { n: 5, m: 3, p: o12 };
	const o10 = { q: 1 };
	const o9 = { n: 6, m: 9, p: o10 };
	const o8 = [o9, o11];
	const o7 = { t: 1, items: o8 };
	const o6 = { q: 4 };
	const o5 = { n: 1, m: 9, p: o6 };
	const o4 = { q: 4 };
	const o3 = { n: 7, m: 6, p: o4 };
	const o2 = [o3, o5];
	const o1 = { t: 9, items: o2 };
	const o0 = [o1, o7];
	return { a: o0, b: o13, z: 7, w: 2 };
}
