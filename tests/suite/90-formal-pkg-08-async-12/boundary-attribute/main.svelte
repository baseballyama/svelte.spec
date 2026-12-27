<script>
	import { calls, q } from './calls.js';

	let s0 = $state(1);
	let s1 = $state(5);
	let failing = $state(false);
	const explode = () => {
		throw new Error('failing');
	};

	const handler = (n) => () => console.log(n);
	globalThis.__formal_pkg_08_async_12_boundary_attribute = {
		calls,
		fail: () => (failing = true),
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
			}
		}
	};
</script>

<svelte:boundary onerror={handler(await q(0, s0))}><b>{s1}</b>{failing ? explode() : null}</svelte:boundary>
