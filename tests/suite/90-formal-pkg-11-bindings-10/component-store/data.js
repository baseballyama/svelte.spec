import { writable } from 'svelte/store';

const inner = { z: true };
const objects = [{ x: true, y: inner, w: true }];

/** A store that logs the calls of `set`, after the change of the properties. */
function logged(id, store) {
	return {
		subscribe: store.subscribe,
		set(v) {
			console.log(`set ${id} ${objects.includes(v) ? 'object 0' : v}`);
			store.set(v);
		}
	};
}

export const stores = [logged(0, writable(true)), logged(1, writable(objects[0]))];
/** The assignments and reads of the test. */
export const api = {};
export const reset = () => ((objects[0].x = objects[0].w = inner.z = true), stores[0].set(true), stores[1].set(objects[0]));
