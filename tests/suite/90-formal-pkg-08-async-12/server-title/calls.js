/** the value of every call of `q`, by its arguments */
const values = {"0,1":11,"1,1":33};
/** every call of `q`: its arguments */
export const calls = (globalThis.__formal_pkg_08_async_12_server_title_calls = []);

export function q(id, request) {
	const key = String([id, request]);
	calls.push(key);
	return new Promise((resolve) => setTimeout(() => resolve(values[key]), Math.max(0, 40 - 5 * calls.length)));
}
