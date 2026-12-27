let count = $state(0);
// svelte-ignore state_referenced_locally, foo, avoid-is
export const copy = [count, count];
// svelte-ignore foo
export const other = count;
export function f() {
	// svelte-ignore perf_avoid_inline_class
	return new (class {})();
}
