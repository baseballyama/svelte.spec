<script>
	import { beforeUpdate, onMount } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 1;
	console.log('S2');
	$: console.log('R2', s0, p0);
	beforeUpdate(() => console.log('B2'));
	onMount(() => console.log('M2'));
</script>

<p id="c2">{s0} {p0} {p1}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
