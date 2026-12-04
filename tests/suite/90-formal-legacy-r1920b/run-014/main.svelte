<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(0);
	let s1 = $state(3);
	let s2 = $state(1);

	run(() => {
		const r = [s1];
		console.log('r1', ...r);
		s1 = (r[0] + 0) % 4;
	});
	run(() => {
		const r = [s2, s0];
		console.log('r2', ...r);
		s2 = (r[1] + 0) % 4;
		s0 = (r[1] + 0) % 4;
	});
</script>

<button onclick={() => { s0 = (2) % 3; s0 = (s0 + 2) % 3; }}>h0</button>
<output>{s0} {s1} {s2}</output>
