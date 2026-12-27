<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_else_if_mount = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#if await q(0, s0)}<b>{1}</b>{:else if await q(1, s1)}<b>{await q(2, s1)}</b>{:else}<b>{await q(3, s0)}</b>{/if}<b>{s1}</b>
