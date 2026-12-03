<script>
	import { beforeUpdate, onMount, afterUpdate } from 'svelte';
	export let p0;
	let s0 = 0;
	let s1 = 0;
	let w = 0;
	let u = 0;
	console.log('S3');
	$: console.log('R3', s0, s1, u);
	beforeUpdate(() => {
		console.log('B3');
		u = (s0 + w + u + p0 + 1) % 3;
	});
	onMount(() => console.log('M3'));
	afterUpdate(() => {
		console.log('A3');
		w = (u + 2) % 3;
	});
</script>

<p id="c3">{s0} {s1} {w} {u} {p0}</p>
<button id="b3-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b3-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
