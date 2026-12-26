<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(12);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_untaken_02 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
			}
		}
	};
</script>

{#each items(s0) as it0}<u>{await q(0, it0)}</u><u>{await q(1, 7)}</u>{/each}
