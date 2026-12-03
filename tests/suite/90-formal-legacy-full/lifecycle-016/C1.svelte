<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 0;
	let w = 0;
	let u = 0;
	console.log('S1');
	$: console.log('R1', p0, p1);
	beforeUpdate(() => {
		console.log('B1');
		u = (w + u + p0 + p1 + 2) % 3;
	});
	onMount(() => console.log('M1'));
	afterUpdate(() => {
		console.log('A1');
		w = (p1 + 2) % 3;
	});
</script>

<p id="c1">{s0} {w} {u} {p0} {p1}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
