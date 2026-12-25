export function make() {
	const o1 = { q: 8 };
	const o3 = {  };
	const o0 = { m: 6, p: o1 };
	const o2 = { n: 8, m: 6, p: o3 };
	const o4 = [o0, o2];
	return { a: o4 };
}
