export function make() {
	const o4 = [1, 6];
	const o3 = { t: 4, items: o4 };
	const o2 = [7];
	const o1 = { t: 8, items: o2 };
	const o0 = [o1, o3];
	return { a: o0 };
}
