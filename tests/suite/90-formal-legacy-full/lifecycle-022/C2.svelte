<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	let s0 = 0;
	let s1 = 1;
	console.log('S2');
	$: console.log('R2', s1, p0);
	beforeUpdate(() => console.log('B2'));
	onMount(() => console.log('M2'));
	afterUpdate(() => console.log('A2'));
</script>

<p id="c2">{s0} {s1} {p0}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b2-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
