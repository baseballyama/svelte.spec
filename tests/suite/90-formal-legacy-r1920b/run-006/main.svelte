<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(3);

	run(() => {
		const r = [s1];
		console.log('r1', ...r);
		s1 = (r[0] + 0) % 2;
	});
	run(() => {
		const r = [s1, s0];
		console.log('r2', ...r);
	});
</script>

<button onclick={() => { s0 = (1) % 6; }}>h0</button>
<button onclick={() => { s0 = (s0 + s1 + 3) % 5; }}>h1</button>
<output>{s0} {s1}</output>
