export function run() {
	const added = $state({ a: 1 });
	added.b = 2;
	const deleted = $state({ a: 1, b: 2 });
	delete deleted.b;
	return [added, deleted].map((p) => {
		try {
			Object.freeze(p);
		} catch (e) {
			return e instanceof TypeError;
		}
	});
}
