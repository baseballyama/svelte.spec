function create() {
	const o0 = { n: 6, m: 9 };
	const o1 = $state({ n: 3, m: 5 });
	const o2 = { v: o1 };
	return { a: 5, b: o0, alias: o1, h: o2, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;
