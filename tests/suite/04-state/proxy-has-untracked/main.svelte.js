export function run() {
	const o = $state({ a: 1 });
	const before = ['a' in o, 'b' in o, 'toString' in o];
	o.b = 1;
	delete o.a;
	const after = ['a' in o, 'b' in o, 'toString' in o];
	return [before, after];
}
