export function make() {
	const o1 = {  };
	const o3 = { q: 5 };
	const o0 = { m: 1, p: o1 };
	const o2 = { m: 1, p: o3 };
	const o4 = [o2, o0];
	return { a: o4, b: o4 };
}
