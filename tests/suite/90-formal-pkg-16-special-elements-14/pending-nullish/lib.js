/** What user code did. */
export const log = [];
/** The name of a value. */
export function name(v) {
	if (v instanceof TypeError) return 'TypeError';
	if (v instanceof Error) return /svelte\.dev\/e\/(\w+)/.exec(v.message)?.[1] ?? v.message.split('\n')[0];
	return typeof v === 'object' && v !== null && 'then' in v ? 'thenable' : typeof v === 'function' ? 'function' : String(v);
}
export function fail(message) {
	throw new Error(message);
}
export function say(s, value = () => s) {
	log.push(s);
	return value();
}
/** Calls the function that a failed snippet gets on the server. */
export const called = (f) => (f.length === 0 && f() === undefined ? 'called' : fail('returned'));

/** The functions that settle the promises of the browser, by name. */
export const settle = {};
const later = (id, ok, value) => (resolve, reject) => {
	const run = ok === undefined ? () => {} : ok ? () => resolve(value) : () => reject(new Error(value));
	if (settle.wait) (settle[id] ??= []).push(run);
	else run();
};
export function promise(id, ok, value) {
	const p = new Promise(later(id, ok, value));
	p.catch(() => {});
	return p;
}
export const thenable = (id, ok, value) => ({ then: later(id, ok, value) });

/** The reset functions, in the order in which this module gets them. */
const resets = [];
function number(reset) {
	if (!resets.includes(reset)) resets.push(reset);
	return resets.indexOf(reset);
}
export function record(value, reset) {
	log.push(`snippet(${name(value)}, reset ${number(reset)})`);
	return '';
}
export const handler = (id, message) => (...args) => {
	log.push(`${id}(${name(args[0])}, reset ${number(args[1])}${args.length === 2 ? '' : `, ${args.length} arguments`})`);
	if (message) fail(message);
};
/** `transformError`: `table` says what it does with an exception, by its name; the result for another one is the string T(name). */
export const transform = (table) => table && ((...args) => {
	log.push(`transform ${args.map(name)}`);
	const [, does, value] = table.find(([e]) => e === name(args[0])) ?? [, 'return', `T(${name(args[0])})`];
	if (does === 'throw') fail(value);
	return Array.isArray(value) ? (value[0] === 'promise' ? promise : thenable)(value[1], ...(value[2] ?? [])) : value;
});
/** Starts a new log. */
export function reset() {
	log.length = resets.length = 0;
	for (const k in settle) delete settle[k];
}
