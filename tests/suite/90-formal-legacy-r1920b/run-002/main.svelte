<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(2);
	let s1 = $state(1);

	run(() => {
		const r = [s1];
		console.log('r1', ...r);
	});
</script>

<button onclick={() => { s1 = (1) % 4; s1 = (s0 + 2) % 5; }}>h0</button>
<output>{s0} {s1}</output>
