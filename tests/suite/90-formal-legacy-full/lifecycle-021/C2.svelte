<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p0;
	let s0 = 1;
	let u = 0;
	console.log('S2');
	$: console.log('R2', s0);
	beforeUpdate(() => {
		console.log('B2');
		u = (s0 + u + 2) % 3;
	});
	afterUpdate(() => console.log('A2'));
</script>

<p id="c2">{s0} {u} {p0}</p>
<button id="b2-s0" on:click={() => (s0 = (s0 + 1) % 3)}>+</button>
