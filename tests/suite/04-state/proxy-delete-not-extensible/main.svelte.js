export function run() {
	const p = $state(Object.preventExtensions({ a: 1 }));
	try {
		delete p.a;
	} catch (e) {
		return e instanceof TypeError;
	}
}
