<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	import C3 from './C3.svelte';
	export let p0;
	export let p1;
	let s0 = 2;
	let s1 = 0;
	console.log('S2');
	$: console.log('R2');
	beforeUpdate(() => console.log('B2'));
	onMount(() => console.log('M2'));
	afterUpdate(() => console.log('A2'));
</script>

<C3 p0={p0} />
<p id="c2">{s0} {s1} {p0} {p1}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b2-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
