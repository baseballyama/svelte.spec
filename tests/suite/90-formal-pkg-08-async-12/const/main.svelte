<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_const = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#if 1}{@const x0 = await q(0, s0)}<b>{x0}</b><b>{await q(1, x0)}</b>{#if 1}<b>{await q(2, s0)}</b>{/if}{/if}<b>{s1}</b>
