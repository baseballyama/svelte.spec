<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(1);

	run(() => {
		const r = [s2];
		console.log('r1', ...r);
	});
	run(() => {
		const r = [s1];
		console.log('r2', ...r);
		s2 = (1) % 3;
	});
</script>

<button onclick={() => { s1 = (s0 + 3) % 6; }}>h0</button>
<button onclick={() => { s2 = (s2 + 3) % 4; }}>h1</button>
<output>{s0} {s1} {s2}</output>
