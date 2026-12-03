<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	export let p1;
	let s0 = 1;
	let w = 0;
	console.log('S4');
	$: console.log('R4', w, p0, p1);
	beforeUpdate(() => console.log('B4'));
	afterUpdate(() => {
		console.log('A4');
		w = (s0 + w + p1 + 2) % 3;
	});
</script>

<p id="c4">{s0} {w} {p0} {p1}</p>
<button id="b4-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
