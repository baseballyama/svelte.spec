<script>
	import { fork } from 'svelte';

	let s0 = $state(0);

	$inspect(s0).with((type, ...values) => console.log(0, type, ...values));

	function write(writes) {
		for (const [i, v] of writes) {
			if (i === 0) s0 = v;
		}
	}

	globalThis.__formal_pkg_06_props_12_defect_same_value = {
		write,
		fork: (writes) => fork(() => write(writes)),
		inspects: []
	};
</script>

<b>{s0}</b>
