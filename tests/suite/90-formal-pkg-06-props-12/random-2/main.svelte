<script>
	import { fork } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived((s0 + s1));
	let d1 = $derived((s1 ? 1 : 0));

	$inspect(s0).with((type, ...values) => console.log(0, type, ...values));
	$inspect(d0).with((type, ...values) => console.log(1, type, ...values));
	$inspect(d1).with((type, ...values) => console.log(2, type, ...values));
	$inspect((s2 ? s0 : s1)).with((type, ...values) => console.log(3, type, ...values));

	function write(writes) {
		for (const [i, v] of writes) {
			if (i === 0) s0 = v;
			if (i === 1) s1 = v;
			if (i === 2) s2 = v;
		}
	}

	globalThis.__formal_pkg_06_props_12_random_2 = {
		write,
		fork: (writes) => fork(() => write(writes)),
		inspects: []
	};
</script>

<b>{s0}</b><b>{s1}</b><b>{s2}</b>
