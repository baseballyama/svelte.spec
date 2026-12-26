/** The code of a Svelte error, or the thrown value. */
export const code = (e) => (e instanceof Error ? (/^\w+/.exec(e.message)?.[0] ?? '') : String(e));
const promises = {};
const deferred = (p) => {
	const d = (promises[p] ??= Promise.withResolvers());
	d.promise.catch(() => {});
	return d;
};
/** The signals, by the render or the call outside any render that got them first. */
const signals = new Map();
let calls = 0;
export const api = {
	log: [],
	/** The new entries of the log by render: how renders that go on in the same step interleave is not specified. */
	take: () => api.log.splice(0).sort((a, b) => a[1] - b[1]),
	say(r, value) { api.log.push(['say', r, String(value)]); return value; },
	load(r, p) { api.log.push(['load', r, p]); return deferred(p).promise; },
	last(a, b) { return b; },
	boom(value) { throw value; },
	signal(r, signal) {
		if (!signals.has(signal)) signals.set(signal, r === null ? 'o' + calls++ : 'r' + r);
		api.log.push(['signal', r, signals.get(signal), signal.aborted]);
		return signal;
	},
	signals: () => [...signals].map(([signal, name]) => [name, signal.aborted]),
	resolve: (p, value) => deferred(p).resolve(value),
	reject: (p, value) => deferred(p).reject(value)
};
