export const out = [];
export const seen = [];

/** Notes the length of the output in each of the next n turns of the microtask queue. */
export function watch(n) {
	if (n === 0) return;
	queueMicrotask(() => {
		seen.push(out.length);
		watch(n - 1);
	});
}
