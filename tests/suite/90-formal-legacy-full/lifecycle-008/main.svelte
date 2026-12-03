<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	import C1 from './C1.svelte';
	let s0 = 0;
	let w = 0;
	let u = 0;
	console.log('S0');
	$: console.log('R0', s0, w);
	beforeUpdate(() => {
		console.log('B0');
		u = (1) % 3;
	});
	onMount(() => console.log('M0'));
	afterUpdate(() => {
		console.log('A0');
		w = (w + 2) % 3;
	});
</script>

<C1 p0={u} p1={u} />
<p id="c0">{s0} {w} {u}</p>
<button id="b0-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
