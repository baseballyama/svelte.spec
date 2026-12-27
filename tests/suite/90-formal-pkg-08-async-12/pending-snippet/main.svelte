<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);
	let s2 = $state(9);

	globalThis.__formal_pkg_08_async_12_pending_snippet = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
				if (i === 2) s2 = v;
			}
		}
	};
</script>

<svelte:boundary><p title={await q(0, s0)}>{#if await q(1, s0)}<b>{await q(2, s2)}</b>{/if}</p>{#snippet pending()}<i>pending</i>{/snippet}</svelte:boundary><b>{s1}</b>
