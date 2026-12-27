<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_text = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<p>{(await q(0, s0)) + s1}</p><p>{(await q(1, 3)) + (await q(2, s1))}</p><b>{s1}</b>
