function create() {
	const o0 = [7, 7];
	const o1 = $state({ n: 7, m: 2 });
	const o2 = { v: o1 };
	return { a: 5, b: o0, alias: o1, h: o2, $w: 8, p: o1 };
}

const data = create();
export const make = () => data;
export const p = data.p;
