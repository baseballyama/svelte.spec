<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	run(() => {
		const r = [s1, s2];
		console.log('r1', ...r);
		s2 = (2) % 4;
	});
	run(() => {
		const r = [s2];
		console.log('r2', ...r);
		s1 = (0) % 4;
	});
</script>

<button onclick={() => { s1 = (s2 + 3) % 4; }}>h0</button>
<output>{s0} {s1} {s2}</output>
