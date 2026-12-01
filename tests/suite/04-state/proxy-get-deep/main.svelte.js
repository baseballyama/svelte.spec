export function run() {
	const nested = { b: 1 };
	const s = $state({ nested });
	const first = s.nested;
	const stable = first === s.nested;
	s.nested = { b: 2 };
	return [first !== nested, stable, s.nested !== first, s.nested.b];
}
