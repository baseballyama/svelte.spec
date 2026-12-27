<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	const tag = (n) => [null,"em","strong"][n];
	globalThis.__formal_pkg_08_async_12_svelte_element = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<svelte:element this={tag(await q(0, s0))} title={await q(1, s1)}>{await q(2, s1)}</svelte:element><b>{s1}</b>
