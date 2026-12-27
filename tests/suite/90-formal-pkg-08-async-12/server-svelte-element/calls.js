/** the value of every call of `q`, by its arguments */
const values = {"0,1":1,"1,5":10,"2,5":20};
/** every call of `q`: its arguments */
export const calls = (globalThis.__formal_pkg_08_async_12_server_svelte_element_calls = []);

export function q(id, request) {
	const key = String([id, request]);
	calls.push(key);
	return new Promise((resolve) => setTimeout(() => resolve(values[key]), Math.max(0, 40 - 5 * calls.length)));
}
