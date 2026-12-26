/** The promises, by the names that the program awaits. */
const promises = {};
const promise = (x) => (promises[x] = Promise.withResolvers()).promise;
export const state = $state({ p: promise('p'), q: promise('q') });
/** Changes the state, and settles the promises. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		if (promises[x]) value.error ? promises[x].reject(new Error(value.error)) : promises[x].resolve(value);
		else state[x] = value;
	}
}
