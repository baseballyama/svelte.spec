<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(3);

	run(() => {
		const r = [s0, s1];
		console.log('r1', ...r);
		s0 = (2) % 2;
	});
	run(() => {
		const r = [s0];
		console.log('r2', ...r);
	});
</script>

<button onclick={() => { s1 = (s0 + s1 + 2) % 5; s0 = (3) % 3; }}>h0</button>
<button onclick={() => { s1 = (2) % 6; s1 = (3) % 3; }}>h1</button>
<output>{s0} {s1}</output>
