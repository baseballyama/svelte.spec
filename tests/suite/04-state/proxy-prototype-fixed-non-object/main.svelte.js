export function run() {
	const s = $state({ a: 1 });
	const names = [];
	for (const v of [undefined, 1, 'x']) {
		for (const set of [Object.setPrototypeOf, Reflect.setPrototypeOf]) {
			try {
				set(s, v);
				names.push('none');
			} catch (e) {
				names.push(e instanceof TypeError);
			}
		}
	}
	return names;
}
