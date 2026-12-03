<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 1;
	let s1 = 1;
	let w = 0;
	console.log('S3');
	$: console.log('R3', s1, p1);
	beforeUpdate(() => console.log('B3'));
	afterUpdate(() => {
		console.log('A3');
		w = (w + p1 + 1) % 3;
	});
</script>

<p id="c3">{s0} {s1} {w} {p0} {p1}</p>
<button id="b3-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
<button id="b3-s1" on:click={() => (s1 = (s1 + 1) % 3)}>+</button>
