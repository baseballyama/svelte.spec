import { writable } from 'svelte/store';

/** The objects that are used as values. */
export const objects = [{}, {}, []];

function show(v, deep) {
	if (Object.is(v, -0)) return '-0';
	if (typeof v === 'bigint') return `${v}n`;
	if (typeof v !== 'object' || v === null) return String(v);
	if (Array.isArray(v)) return `[${v.map((x) => show(x, true)).join(',')}]`;
	return `{${Object.keys(v).map((k) => `${k}:${show(v[k], true)}`).join(',')}}`;
}

/** The argument of `set`: which object it is. */
function argument(v) {
	if (typeof v !== 'object' || v === null) return show(v);
	return objects.includes(v) ? `object ${objects.indexOf(v)}` : 'new object';
}

/** Log a value, or the error that its evaluation throws. */
export function say(get) {
	let text;
	try {
		text = show(get());
	} catch (e) {
		text = e instanceof TypeError ? 'TypeError' : /\b[a-z]+(_[a-z]+)+\b/.exec(e.message)[0];
	}
	console.log(text);
	return '';
}

/** A store that logs the calls of the methods of `store`. */
function logged(id, store, log = console.log) {
	return {
		subscribe(run) {
			log(`subscribe ${id}`);
			const result = store.subscribe(run);
			const stop = () => {
				log(`unsubscribe ${id}`);
				if (typeof result === 'function') result();
				else result.unsubscribe();
			};
			return typeof result === 'function' ? stop : { unsubscribe: stop };
		},
		set(v) {
			log(`set ${id} ${argument(v)}`);
			store.set(v);
		}
	};
}

export const stores = [
	logged(0, writable('first')),
	logged(1, writable(objects[0]))
];

objects[0].x = 1;
objects[0].o = objects[1];
objects[0].l = objects[2];
objects[1].y = 2;
objects[2].push(3, 4);
