<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	let s0 = 2;
	let u = 0;
	console.log('S2');
	$: console.log('R2', u);
	beforeUpdate(() => {
		console.log('B2');
		u = (s0 + u + p0 + 1) % 3;
	});
	onMount(() => console.log('M2'));
	afterUpdate(() => console.log('A2'));
</script>

<p id="c2">{s0} {u} {p0}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
