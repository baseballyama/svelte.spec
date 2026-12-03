<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 0;
	let w = 0;
	console.log('S3');
	$: console.log('R3', s0, w);
	beforeUpdate(() => console.log('B3'));
	afterUpdate(() => {
		console.log('A3');
		w = (w + p0 + 2) % 3;
	});
</script>

<p id="c3">{s0} {w} {p0} {p1}</p>
<button id="b3-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
