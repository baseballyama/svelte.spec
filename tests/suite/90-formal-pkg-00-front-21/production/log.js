/** The text of a value: the entries of arrays and plain objects are written out. */
const text = (v) => {
	if (typeof v === 'function') return '[function]';
	if (v instanceof Promise) return '[promise]';
	if (v instanceof Error) return v.name + '!';
	if (Array.isArray(v)) return '[' + Array.from({ length: v.length }, (_, i) => text(v[i])).join(', ') + ']';
	if (typeof v === 'object' && v !== null) return '{' + Object.keys(v).map((k) => k + ': ' + text(v[k])).join(', ') + '}';
	return String(v);
};

/** The output of a module. */
export const log = (...values) => console.log(values.map(text).join(' '));

/** `act()` as a test performs it: an error that is not caught is a line of the output. */
export async function perform(act) {
	try {
		await act();
	} catch (e) {
		log('throws', e);
	}
	await new Promise((f) => setTimeout(f));
}
