/** @param {any} e */
export const read = (e) => /^(?:https:\/\/svelte\.dev\/e\/)?([a-z_0-9]+)/.exec(e?.message)?.[1] ?? String(e);
/** @param {() => unknown} f */
export function code(f) {
	try {
		f();
	} catch (e) {
		return read(e);
	}
	return 'no error';
}
/** @param {() => unknown} f */
export async function late(f) {
	try {
		await f();
	} catch (e) {
		return read(e);
	}
	return 'no error';
}
