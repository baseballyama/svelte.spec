<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(1);
	let s1 = $state(0);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig === true ? getAbortSignal() : sig;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the value of a derived that requests its own signal
	const own = (request) => ({ request, signal: getAbortSignal() });

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_abort_04 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#if s0}{@const own0 = own(s1)}<u>{await q(0, own0.request, own0.signal)}</u>{@const own1 = own(7)}<u>{await q(1, own1.request, own1.signal)}</u>{/if}
