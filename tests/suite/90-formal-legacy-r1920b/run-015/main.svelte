<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(3);
	let s1 = $state(1);
	let s2 = $state(1);

	run(() => {
		const r = [s1];
		console.log('r1', ...r);
		s1 = (0) % 3;
	});
	run(() => {
		const r = [s0];
		console.log('r2', ...r);
	});
</script>

<button onclick={() => { s0 = (s0 + 3) % 3; }}>h0</button>
<button onclick={() => { s2 = (s2 + 1) % 5; }}>h1</button>
<output>{s0} {s1} {s2}</output>
