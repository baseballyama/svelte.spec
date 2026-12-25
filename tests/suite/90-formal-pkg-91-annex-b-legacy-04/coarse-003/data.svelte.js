function create() {
	const o0 = [9, 4];
	const o1 = $state({ n: 8, m: 7 });
	const o2 = { v: o1 };
	const o3 = { n: 6, m: 6 };
	return { a: 9, b: o0, alias: o1, h: o2, $w: o3, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;
