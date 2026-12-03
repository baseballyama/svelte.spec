<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 1;
	let w = 0;
	let u = 0;
	console.log('S2');
	$: console.log('R2', u);
	beforeUpdate(() => {
		console.log('B2');
		u = (s0 + u + p1 + 1) % 3;
	});
	onMount(() => console.log('M2'));
	afterUpdate(() => {
		console.log('A2');
		w = (w + u + p0 + p1 + 2) % 3;
	});
</script>

<p id="c2">{s0} {w} {u} {p0} {p1}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
