<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_render = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#snippet part(p0, p1, p2)}<b>{p0 + p2}</b><b>{await q(2, p0)}</b><b>{p1}</b>{/snippet}{@render part(await q(0, s0), await q(1, s0), s1)}<b>{s1}</b>
