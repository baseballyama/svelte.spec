export function make() {
	const o1 = {  };
	const o3 = {  };
	const o0 = { m: 5, p: o1 };
	const o2 = { m: 6, p: o3 };
	const o4 = [o2, o0];
	return { a: o4 };
}
