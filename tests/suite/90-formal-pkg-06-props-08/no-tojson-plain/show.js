/** A value in a form that shows holes and the kinds of objects. */
export function show(v) {
	if (v === undefined) return { $: 'undefined' };
	if (typeof v === 'function') return { $: 'original' };
	if (v === null || typeof v !== 'object') return v;
	if (v instanceof EventTarget) return { $: 'EventTarget' };
	if (v instanceof Date) return { $: 'Date' };
	if (v instanceof Map) return { $: 'Map', entries: [...v].flat().map(show) };
	if (v instanceof Set) return { $: 'Set', entries: [...v].map(show) };
	if (Array.isArray(v)) return Array.from({ length: v.length }, (_, i) => (i in v ? show(v[i]) : { $: 'hole' }));
	if (Object.getPrototypeOf(v) !== Object.prototype) return { $: 'original' };
	return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, show(x)]));
}
