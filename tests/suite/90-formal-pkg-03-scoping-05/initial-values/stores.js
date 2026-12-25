import { writable } from 'svelte/store';

/** The objects that are used as values; their names are their numbers in the model. */
export const objects = Array.from({ length: 20 }, (_, n) => ({ n }));

const show = (v) => (Object.is(v, -0) ? '-0' : typeof v === 'object' && v !== null ? `object ${v.n}` : String(v));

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

/** A store that passes every value that it is set to, with a log of the calls of its methods. */
export function custom(id, { init, first, reads, returns = 'function' }) {
	let value = init;
	const subscribers = new Set();
	return {
		subscribe(run) {
			console.log(`subscribe ${id}`);
			reads?.();
			subscribers.add(run);
			for (const v of first ?? [value]) run(v);
			let result;
			function stop() {
				console.log(`unsubscribe ${id}${this === result ? ' with this' : ''}`);
				subscribers.delete(run);
			}
			if (returns === 'function') result = stop;
			if (returns === 'object') result = { unsubscribe: stop };
			if (returns === 'null') result = null;
			if (returns === 'both') result = Object.assign(() => console.log('wrong function'), { unsubscribe: stop });
			return result;
		},
		set(v) {
			console.log(`set ${id} ${show(v)}`);
			value = v;
			for (const run of [...subscribers]) run(v);
		}
	};
}

/** `writable` of svelte/store with the same log. */
export function logged(id, init) {
	const store = writable(init);
	return {
		subscribe(run) {
			console.log(`subscribe ${id}`);
			const stop = store.subscribe(run);
			return () => {
				console.log(`unsubscribe ${id}`);
				stop();
			};
		},
		set(v) {
			console.log(`set ${id} ${show(v)}`);
			store.set(v);
		}
	};
}
