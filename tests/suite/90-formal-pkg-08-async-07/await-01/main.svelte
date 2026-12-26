<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(1);
	let s1 = $state(1);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_await_01 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<b>{s0}</b><svelte:boundary><div>{#await await q(0, s0)}<i>pending</i>{:then v}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}<u>{await q(1, s1)}</u><s>{$effect.pending()}</s></div>{#snippet pending()}<i>p</i>{/snippet}</svelte:boundary>
