<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);
	let s2 = $state(9);

	globalThis.__formal_pkg_08_async_12_overlapping = {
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

{#if await q(0, s0)}<b title={await q(1, s2)}>{s0}</b>{:else}<i>{s0}</i>{/if}<b>{s1}</b>
