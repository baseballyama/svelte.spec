<script>
	import { getAbortSignal } from 'svelte';
	import Effect from './Effect.svelte';

	let s0 = $state(1);
	let s1 = $state(0);

	// every evaluation of an async expression: [expression, request], and its promise
	const calls = [];

	function q(id, request, sig = false) {
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));
	}

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);

	globalThis.__formal_pkg_08_async_07_withdraw_00 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<s>{$effect.pending()}</s><svelte:boundary><div><b>{s1}</b><Effect id={1} v={s1} />{#if s0}<u>{await q(0, s1)}</u><Effect id={2} v={s1} />{:else}<Effect id={3} v={s1} />{/if}</div>{#snippet pending()}<i>p</i>{/snippet}</svelte:boundary>
