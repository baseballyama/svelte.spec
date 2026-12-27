<script>
	import { calls, q } from './calls.js';
	import Child from './Child.svelte';

	let s0 = $state(1);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_prop = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<Child p0={await q(0, s0)} {...{ p1: await q(1, 3) }} p2={s1} /><b>{s1}</b>
