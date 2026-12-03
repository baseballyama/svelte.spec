<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	let s0 = 1;
	let u = 0;
	console.log('S1');
	$: console.log('R1', p0);
	beforeUpdate(() => {
		console.log('B1');
		u = (s0 + 2) % 3;
	});
	afterUpdate(() => console.log('A1'));
</script>

<p id="c1">{s0} {u} {p0}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
