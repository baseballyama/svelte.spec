<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 2;
	let s1 = 0;
	let u = 0;
	console.log('S1');
	$: console.log('R1');
	beforeUpdate(() => {
		console.log('B1');
		u = (s0 + u + p1 + 2) % 3;
	});
	onMount(() => console.log('M1'));
	afterUpdate(() => console.log('A1'));
</script>

<p id="c1">{s0} {s1} {u} {p0} {p1}</p>
<button id="b1-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b1-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
