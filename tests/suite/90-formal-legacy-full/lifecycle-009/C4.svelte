<script>
	import { onMount, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 1;
	console.log('S4');
	$: console.log('R4', s0);
	onMount(() => console.log('M4'));
	afterUpdate(() => console.log('A4'));
</script>

<p id="c4">{s0} {p0} {p1}</p>
<button id="b4-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
