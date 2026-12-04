<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(1);
	let s1 = $state(2);

	run(() => {
		const r = [s0];
		console.log('r1', ...r);
		s0 = (1) % 4;
	});
</script>

<button onclick={() => { s1 = (s0 + 3) % 3; }}>h0</button>
<button onclick={() => { s0 = (s1 + 2) % 4; }}>h1</button>
<output>{s0} {s1}</output>
