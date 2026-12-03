<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 0;
	let w = 0;
	console.log('S1');
	$: console.log('R1', s0, p1);
	beforeUpdate(() => console.log('B1'));
	afterUpdate(() => {
		console.log('A1');
		w = (w + p0 + 2) % 3;
	});
</script>

<p id="c1">{s0} {w} {p0} {p1}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
