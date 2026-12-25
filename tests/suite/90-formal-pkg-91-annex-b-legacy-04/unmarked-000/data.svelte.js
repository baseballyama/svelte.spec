function create() {
	const o0 = { n: 9, m: 7 };
	const o2 = $state({ q: 8 });
	const o1 = $state({ n: 6, p: o2 });
	const o3 = { v: o1 };
	return { a: 9, b: o0, alias: o1, h: o3, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;
