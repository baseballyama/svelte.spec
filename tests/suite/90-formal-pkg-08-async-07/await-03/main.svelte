<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(1);
	let s1 = $state(0);
	let s2 = $state(0);
	let s3 = $state(0);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_await_03 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
				if (i === 2) s2 = v;
				if (i === 3) s3 = v;
			}
		}
	};
</script>

{#if s0}{#await await q(0, s1, true)}<i>pending</i>{:then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}{/if}<u>{await q(1, s2)}</u><u>{await q(2, s3)}</u>
