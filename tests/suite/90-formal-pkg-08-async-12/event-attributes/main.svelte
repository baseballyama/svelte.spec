<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	const handler = (n) => () => console.log(n);
	globalThis.__formal_pkg_08_async_12_event_attributes = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<svelte:window onping={handler(await q(0, s0))} /><svelte:document onping={handler(await q(0, s0))} /><svelte:body onping={handler(await q(0, s0))} /><button onping={handler(await q(0, s0))}></button><b>{s1}</b>
