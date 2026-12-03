<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import C2 from './C2.svelte';
	export let p0;
	let s0 = 1;
	let w = 0;
	let u = 0;
	console.log('S1');
	beforeUpdate(() => {
		console.log('B1');
		u = (1) % 3;
	});
	afterUpdate(() => {
		console.log('A1');
		w = (1) % 3;
	});
</script>

<C2 p0={p0} />
<p id="c1">{s0} {w} {u} {p0}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
