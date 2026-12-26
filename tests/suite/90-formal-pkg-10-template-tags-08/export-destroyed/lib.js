/** The value of a function, or the code of its exception, or 'threw' for an exception without a code. */
export function attempt(f) {
	try {
		return f();
	} catch (e) {
		return code(e) ?? 'threw';
	}
}

/** The runtime error code of an exception. */
export function code(e) {
	return /^[a-z]+(_[a-z]+)+(?=\n|$)/.exec(e?.message ?? '')?.[0];
}

/** An attachment that logs its runs and teardowns. */
export const probe = (v) => () => {
	console.log('+' + v);
	return () => console.log('-' + v);
};

export let none = null;
