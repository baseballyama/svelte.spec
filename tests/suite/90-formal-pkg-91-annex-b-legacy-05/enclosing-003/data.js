export function make() {
	const o12 = { q: 9 };
	const o11 = { n: 8, m: 6, p: o12 };
	const o10 = { q: 1 };
	const o9 = { n: 6, m: 3, p: o10 };
	const o8 = [o9, o11];
	const o7 = { t: 6, items: o8 };
	const o6 = { q: 9 };
	const o5 = { n: 8, m: 6, p: o6 };
	const o4 = [o5];
	const o3 = { t: 9, items: o4 };
	const o2 = [o3, o7];
	const o1 = { t: 2, items: o2 };
	const o0 = [o1];
	return { a: o0 };
}
