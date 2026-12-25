export function make() {
	const o8 = [2];
	const o7 = { t: 3, items: o8 };
	const o6 = [o7];
	const o5 = { t: 3, items: o6 };
	const o4 = [2, 7];
	const o3 = { t: 8, items: o4 };
	const o2 = [o3];
	const o1 = { t: 9, items: o2 };
	const o0 = [o1, o5];
	return { a: o0, b: o0 };
}
