<script>
	import { beforeUpdate, onMount } from 'svelte';
	export let p0;
	let s0 = 0;
	let s1 = 2;
	console.log('S3');
	$: console.log('R3', p0);
	beforeUpdate(() => console.log('B3'));
	onMount(() => console.log('M3'));
</script>

<p id="c3">{s0} {s1} {p0}</p>
<button id="b3-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b3-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
