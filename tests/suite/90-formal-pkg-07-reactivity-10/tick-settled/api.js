/** The variables of the programs. */
export const V = [];
/** The signals, in the order in which they were first returned. */
const signals = [];
const promises = [];
const show = (v) =>
	v instanceof AbortSignal ? 'signal ' + number(v) : v instanceof Promise ? 'promise' : String(v);
const number = (s) => (signals.includes(s) ? signals.indexOf(s) : signals.push(s) - 1);
const deferred = (p) => {
	const d = (promises[p] ??= Promise.withResolvers());
	d.promise.catch(() => {});
	return d;
};

export const api = {
	options: { transformError: (e) => e },
	log: [],
	signals: () => signals.map((s) => s.aborted),
	/** Call a function of svelte, and record how the call ends. */
	call(name, fn) {
		let value;
		try {
			value = fn();
		} catch (e) {
			api.log.push([name, 'throws', show(e)]);
			throw e;
		}
		api.log.push(value instanceof AbortSignal ? [name, show(value), value.aborted] : [name, show(value)]);
		return value;
	},
	say: (v) => void api.log.push(['say', show(v)]),
	none: () => '',
	raise(e) { throw e; },
	attempt(a, b) {
		try { return a(); } catch (e) { return b(e); }
	},
	then: (p, fn) => void p.then(fn, () => {}),
	read: (result) => void result.body,
	start: (result) => result.then(() => undefined, () => undefined),
	host: (p) => deferred(p).promise,
	resolve: (p, v) => deferred(p).resolve(v),
	reject: (p, v) => deferred(p).reject(v)
};
