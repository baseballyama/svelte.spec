<script>
	import { run } from 'svelte/legacy';

	let s0 = $state(2);
	let s1 = $state(0);
	let s2 = $state(1);

	run(() => {
		const r = [s1];
		console.log('r1', ...r);
		s1 = (r[0] + 1) % 3;
	});
</script>

<button onclick={() => { s1 = (s0 + 1) % 3; s1 = (s2 + s1 + 3) % 4; }}>h0</button>
<output>{s0} {s1} {s2}</output>
