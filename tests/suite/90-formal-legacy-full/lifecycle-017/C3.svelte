<script>
	import { beforeUpdate, onMount } from 'svelte';
	import C4 from './C4.svelte';
	export let p0;
	export let p1;
	let s0 = 2;
	console.log('S3');
	$: console.log('R3', s0, p0, p1);
	beforeUpdate(() => console.log('B3'));
	onMount(() => console.log('M3'));
</script>

<C4 p0={p1} p1={p1} />
<p id="c3">{s0} {p0} {p1}</p>
<button id="b3-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
