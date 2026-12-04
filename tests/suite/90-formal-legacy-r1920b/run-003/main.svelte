<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(2);
	let s1 = $state(0);
	let s2 = $state(0);

	run(() => {
		const r = [s2];
		console.log('r1', ...r);
	});
	run(() => {
		const r = [s0, s1];
		console.log('r2', ...r);
		s0 = (2) % 2;
		s1 = (r[0] + 2) % 4;
	});
	run(() => {
		const r = [s2];
		console.log('r3', ...r);
	});
</script>

<button onclick={() => { s1 = (s2 + 1) % 4; s2 = (s1 + 1) % 3; }}>h0</button>
<output>{s0} {s1} {s2}</output>
