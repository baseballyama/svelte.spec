<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(1);
	let s1 = $state(0);

	run(() => {
		const r = [s1, s0];
		console.log('r1', ...r);
	});
</script>

<button onclick={() => { s1 = (s0 + 1) % 6; }}>h0</button>
<output>{s0} {s1}</output>
