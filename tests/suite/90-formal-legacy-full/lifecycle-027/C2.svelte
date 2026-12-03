<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 0;
	let s1 = 2;
	let w = 0;
	console.log('S2');
	$: console.log('R2', s1, p1);
	beforeUpdate(() => console.log('B2'));
	onMount(() => console.log('M2'));
	afterUpdate(() => {
		console.log('A2');
		w = (s0 + s1 + w + p0 + 1) % 3;
	});
</script>

<p id="c2">{s0} {s1} {w} {p0} {p1}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b2-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
