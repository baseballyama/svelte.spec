<script>
	import { calls, q } from './calls.js';

	let s0 = $state(0);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_destroyed = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#if s0}{#if await q(0, s1)}<b>{1}</b>{/if}{#key await q(1, s1)}<b>{2}</b>{/key}<p title={await q(2, s1)}></p>{/if}<b>{s1}</b>
