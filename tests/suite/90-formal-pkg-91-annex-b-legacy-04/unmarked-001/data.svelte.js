function create() {
	const o0 = [7, 6];
	const o2 = $state({ q: 3 });
	const o1 = $state({ n: 7, p: o2 });
	const o3 = { v: o1 };
	const o4 = { n: 7, m: 9 };
	return { a: 6, b: o0, alias: o1, h: o3, $w: o4, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;
