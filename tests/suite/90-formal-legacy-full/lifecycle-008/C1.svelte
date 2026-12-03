<script>
	import { afterUpdate } from 'svelte';
	import C2 from './C2.svelte';
	export let p0;
	export let p1;
	let s0 = 0;
	let s1 = 0;
	console.log('S1');
	$: console.log('R1', s0, s1);
	afterUpdate(() => console.log('A1'));
</script>

<C2 p0={p0} />
<p id="c1">{s0} {s1} {p0} {p1}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b1-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
