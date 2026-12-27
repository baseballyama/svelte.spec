<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	const titled = (n) => ({ title: n });
	globalThis.__formal_pkg_08_async_12_spread = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<p {...titled(await q(0, s0))}><b>{s1}</b></p>
