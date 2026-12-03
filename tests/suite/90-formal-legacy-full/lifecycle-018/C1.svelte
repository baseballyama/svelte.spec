<script>
	import { beforeUpdate, onMount } from 'svelte';
	export let p0;
	let s0 = 1;
	let s1 = 2;
	console.log('S1');
	beforeUpdate(() => console.log('B1'));
	onMount(() => console.log('M1'));
</script>

<p id="c1">{s0} {s1} {p0}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b1-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
