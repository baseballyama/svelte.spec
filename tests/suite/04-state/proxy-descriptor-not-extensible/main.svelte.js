export function run() {
	const p = $state(Object.preventExtensions({ a: 1 }));
	p.b = 2;
	const result = [p.b];
	try {
		Object.getOwnPropertyDescriptor(p, 'b');
	} catch (e) {
		result.push(e instanceof TypeError);
	}
	return result;
}
