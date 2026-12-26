export function run() {
	const p = $state(Object.defineProperties({}, {
		a: { value: 1, configurable: true, enumerable: true },
		b: { value: 1, configurable: true, enumerable: true },
		c: { value: 1, configurable: true, enumerable: true }
	}));
	Object.defineProperty(p, 'a', { value: 2 });
	p.a = 3;
	delete p.b;
	p.b = 4;
	p.c = 5;
	return [p.a, p.b, p.c];
}
