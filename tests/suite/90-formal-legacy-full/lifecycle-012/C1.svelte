<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	import C2 from './C2.svelte';
	export let p0;
	let s0 = 1;
	let w = 0;
	console.log('S1');
	$: console.log('R1', p0);
	beforeUpdate(() => console.log('B1'));
	onMount(() => console.log('M1'));
	afterUpdate(() => {
		console.log('A1');
		w = (w + 2) % 3;
	});
</script>

<C2 p0={s0} />
<p id="c1">{s0} {w} {p0}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
