/** A writable store that logs calls to set. @param {any} initial */
export function logged(initial) {
	let value = initial;
	const subs = new Set();
	return {
		subscribe(fn) {
			subs.add(fn);
			fn(value);
			return () => subs.delete(fn);
		},
		set(v) {
			console.log('set', v);
			value = v;
			for (const fn of subs) fn(value);
		}
	};
}
