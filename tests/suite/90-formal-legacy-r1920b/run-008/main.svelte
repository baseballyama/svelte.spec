<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(2);

	run(() => {
		const r = [s0, s1];
		console.log('r1', ...r);
	});
</script>

<button onclick={() => { s0 = (2) % 5; }}>h0</button>
<output>{s0} {s1}</output>
