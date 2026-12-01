/** @param {any} initial @param {string} name */
export function quiet(initial, name) {
	let value = initial;
	const subs = new Set();
	return {
		subscribe(fn) {
			subs.add(fn);
			fn(value);
			return () => subs.delete(fn);
		},
		set(v) {
			console.log(name, 'set', typeof v === 'bigint' ? v : JSON.stringify(v));
			value = v;
			for (const fn of subs) fn(value);
		}
	};
}
