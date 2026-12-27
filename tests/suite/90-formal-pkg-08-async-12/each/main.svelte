<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	// the digits of n: a collection with one item for each
	const items = (n) => (n ? [...String(n)].map(Number) : []);
	globalThis.__formal_pkg_08_async_12_each = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#each items(await q(0, s0)) as x0 (x0)}<b>{(await q(1, x0)) + x0}</b>{:else}<b>{await q(2, s1)}</b>{/each}
