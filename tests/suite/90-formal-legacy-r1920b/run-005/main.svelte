<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(3);
	let s1 = $state(0);
	let s2 = $state(0);

	run(() => {
		const r = [s2];
		console.log('r1', ...r);
		s2 = (r[0] + 1) % 3;
	});
	run(() => {
		const r = [s2];
		console.log('r2', ...r);
		s2 = (r[0] + 0) % 4;
	});
	run(() => {
		const r = [s0];
		console.log('r3', ...r);
		s0 = (r[0] + 0) % 3;
	});
</script>

<button onclick={() => { s2 = (2) % 6; s1 = (s1 + 2) % 5; }}>h0</button>
<output>{s0} {s1} {s2}</output>
