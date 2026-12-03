<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 1;
	console.log('S1');
	$: console.log('R1', p0, p1);
	beforeUpdate(() => console.log('B1'));
	afterUpdate(() => console.log('A1'));
</script>

<p id="c1">{s0} {p0} {p1}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
