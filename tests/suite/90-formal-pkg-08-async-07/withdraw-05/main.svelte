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

	globalThis.__formal_pkg_08_async_07_withdraw_05 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<svelte:boundary><div>{#if s0}<svelte:boundary><div><u>{await q(0, s1)}</u></div>{#snippet pending()}<i>p</i>{/snippet}</svelte:boundary>{/if}<u>{await q(1, s1)}</u><Effect id={1} v={s0} /></div>{#snippet pending()}<i>p</i>{/snippet}</svelte:boundary>
