const code = (e) => (typeof e === 'number' ? e : (/^(?:https:\/\/svelte\.dev\/e\/)?(\w+)/.exec(e.message)?.[1] ?? String(e)));
const promises = {};
/** The promise of a call: the same one for the same arguments. */
const deferred = (p, arg) => (promises[`${p}:${arg}`] ??= Promise.withResolvers());

const s = $state([]);
export const alive = $state([true,true,true,true,true,true,true]);
export const api = {
	log: [],
	s,
	say(value) { api.log.push(['say', value]); },
	ctx(key, value) { api.log.push(['ctx', key, value ?? null]); return value ?? -1; },
	load(p, arg = null) { api.log.push(['load', p, arg]); return deferred(p, arg).promise; },
	error(e) { api.log.push(['error', code(e)]); },
	rejected(e) { api.log.push(['reject', code(e)]); }
};

/** The inputs of the model. */
export const inputs = {
	settle([p, arg, value]) { deferred(p, arg).resolve(value); },
	reject([p, arg, value]) { deferred(p, arg).reject(value); },
	write([i, value]) { api.s[i] = value; },
	destroy(c) { alive[c] = false; }
};
