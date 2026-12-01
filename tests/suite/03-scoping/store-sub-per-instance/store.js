/** @param {any} initial @param {string} name */
export function logged(initial, name) {
	let value = initial;
	const subs = new Set();
	return {
		subscribe(fn) {
			console.log(`${name}: subscribe`);
			subs.add(fn);
			fn(value);
			return () => {
				console.log(`${name}: unsubscribe`);
				subs.delete(fn);
			};
		},
		set(v) {
			console.log(`${name}: set ${JSON.stringify(v)}`);
			value = v;
			for (const fn of subs) fn(value);
		}
	};
}

export const shared = logged(1, 'shared');
