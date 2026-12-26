<script>
	import { getAbortSignal } from 'svelte';
	import Effect from './Effect.svelte';

	let s0 = $state(0);
	let s1 = $state(1);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_content_03 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<b>{s0}</b>{#if s0}<u>{await q(0, s1)}</u><svelte:boundary><div><u>{await q(1, s1)}</u><Effect id={1} v={s1} /></div>{#snippet pending()}<i>p</i>{/snippet}</svelte:boundary>{:else}<b>{9}</b>{/if}
