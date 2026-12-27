<script>
	import { fork } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s0 + s1));

	$inspect(s0).with((type, ...values) => console.log(0, type, ...values));
	$inspect(d0).with((type, ...values) => console.log(1, type, ...values));
	$inspect(s1, s0).with((type, ...values) => console.log(2, type, ...values));

	// the evaluations of the async expressions: [expression, request], and the promise
	const calls = [];
	const q = (id, request) => new Promise((resolve) => calls.push({ key: [id, request], resolve }));

	function write(writes) {
		for (const [i, v] of writes) {
			if (i === 0) s0 = v;
			if (i === 1) s1 = v;
		}
	}

	globalThis.__formal_pkg_06_props_12_random_async_2 = {
		calls,
		write,
		fork: (writes) => fork(() => write(writes)),
		inspects: []
	};
</script>

<b>{s0}</b><b>{s1}</b><u>{await q(0, s0)}</u>
