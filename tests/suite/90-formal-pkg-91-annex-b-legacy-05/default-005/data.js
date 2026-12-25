export function make() {
	const o1 = { q: 8 };
	const o3 = {  };
	const o0 = { m: 8, p: o1 };
	const o2 = { m: 3, p: o3 };
	const o4 = [o0, o2];
	return { a: o4, b: o4 };
}
