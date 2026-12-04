<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(3);
	let s2 = $state(0);

	run(() => {
		const r = [s1];
		console.log('r1', ...r);
	});
</script>

<button onclick={() => { s2 = (s1 + 3) % 6; s1 = (s2 + 1) % 6; }}>h0</button>
<output>{s0} {s1} {s2}</output>
