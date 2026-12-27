<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);

	globalThis.__formal_pkg_08_async_12_await = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

{#await await q(0, s0)}<i>{s1}</i>{:then x0}<b>{x0}</b>{:catch error}{@const x0 = error.message}<u>{x0}</u>{/await}<b>{s1}</b>
